param(
    [ValidateSet('Install','Restore','Check')][string]$Mode = 'Install',
    [string]$GameDir = ''
)
# 한글패치 설치기 (M2 엔진 windata\alldata 묶음용, 게임 데이터 미포함 차분 패치)
#   바꿀 파일마다 내 PC의 원본을 풀어 내용을 SHA-256으로 확인하고, 차분(B4K1)으로 한글 파일을 만든 뒤
#   alldata.bin 뒤에 덧붙이고 목록(alldata.psb.m)만 바꾼다. 실행 파일과 원래 자료는 건드리지 않는다.
#   어느 상점에서 산 게임인지는 따지지 않는다. 바꿀 파일의 내용이 모두 같으면 설치한다.
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version 2
Add-Type -AssemblyName System.IO.Compression
Add-Type -AssemblyName System.IO.Compression.FileSystem
Add-Type -ReferencedAssemblies System.IO.Compression, System.Core -TypeDefinition @'
using System;
using System.IO;
using System.IO.Compression;
using System.Text;
using System.Collections.Generic;
using System.Security.Cryptography;
using System.Threading;
using System.Threading.Tasks;
public static class KoMdf {
    static uint[] Twist(uint[] s) {
        const int N = 624; uint[] m = new uint[N]; m[0] = 19650218;
        for (int t = 1; t < N; t++) m[t] = 1812433253u * (m[t - 1] ^ (m[t - 1] >> 30)) + (uint)t;
        int i = 1, j = 0;
        for (int k = 0; k < N; k++) { m[i] = (m[i] ^ ((m[i - 1] ^ (m[i - 1] >> 30)) * 1664525u)) + s[j] + (uint)j; if (++i >= N) { m[0] = m[N - 1]; i = 1; } if (++j >= s.Length) j = 0; }
        for (int k = 0; k < N - 1; k++) { m[i] = (m[i] ^ ((m[i - 1] ^ (m[i - 1] >> 30)) * 1566083941u)) - (uint)i; if (++i >= N) { m[0] = m[N - 1]; i = 1; } }
        m[0] = 0x80000000u; uint[] o = new uint[16];
        for (int k = 0; k < 16; k++) {
            uint y = (m[k] & 0x80000000u) | (m[k + 1] & 0x7fffffffu); y = m[k + 397] ^ (y >> 1) ^ ((y & 1) != 0 ? 0x9908b0dfu : 0u);
            y ^= y >> 11; y ^= (y << 7) & 0x9d2c5680u; y ^= (y << 15) & 0xefc60000u; y ^= y >> 18; o[k] = y;
        }
        return o;
    }
    static void Xor(byte[] b, int start, string key) {
        byte[] h; using (MD5 md = MD5.Create()) h = md.ComputeHash(Encoding.UTF8.GetBytes("25G/xpvTbsb+6" + key));
        uint[] s = new uint[4]; for (int i = 0; i < 4; i++) s[i] = BitConverter.ToUInt32(h, i * 4);
        uint[] w = Twist(s); byte[] ks = new byte[64]; for (int i = 0; i < 16; i++) Buffer.BlockCopy(BitConverter.GetBytes(w[i]), 0, ks, i * 4, 4);
        for (int i = start; i < b.Length; i++) b[i] ^= ks[(i - start) & 63];
    }
    public static byte[] Unpack(byte[] d, string key) {
        if (d.Length < 16 || d[0] != 'm' || d[1] != 'd' || d[2] != 'f') throw new InvalidDataException("mdf가 아닙니다");
        int n = BitConverter.ToInt32(d, 4); if (n < 0) throw new InvalidDataException("mdf 크기가 이상합니다");
        byte[] b = (byte[])d.Clone(); Xor(b, 8, key); if ((b[8] & 15) != 8) throw new InvalidDataException("mdf를 풀 수 없습니다");
        byte[] o = new byte[n]; int p = 0;
        using (DeflateStream z = new DeflateStream(new MemoryStream(b, 10, b.Length - 10), CompressionMode.Decompress)) { while (p < n) { int r = z.Read(o, p, n - p); if (r <= 0) throw new InvalidDataException("mdf가 잘렸습니다"); p += r; } }
        return o;
    }
    public static byte[] Pack(byte[] a, string key) {
        MemoryStream m = new MemoryStream(a.Length / 3 + 64); m.Write(new byte[] { (byte)'m', (byte)'d', (byte)'f', 0 }, 0, 4); m.Write(BitConverter.GetBytes(a.Length), 0, 4); m.WriteByte(0x78); m.WriteByte(0xDA);
        using (DeflateStream z = new DeflateStream(m, CompressionLevel.Optimal, true)) z.Write(a, 0, a.Length);
        uint s1 = 1, s2 = 0; for (int t = 0; t < a.Length; ) { int e = Math.Min(a.Length, t + 3800); for (; t < e; t++) { s1 += a[t]; s2 += s1; } s1 %= 65521; s2 %= 65521; }
        m.WriteByte((byte)(s2 >> 8)); m.WriteByte((byte)s2); m.WriteByte((byte)(s1 >> 8)); m.WriteByte((byte)s1);
        byte[] b = m.ToArray(); Xor(b, 8, key); return b;
    }
}
// 목록(PSB)을 읽고, file_info의 위치·크기만 바꿔 다시 쓴다.
public class KoIndex {
    class Node { public byte[] raw; public List<Node> list; public List<int> keys; }
    byte[] d; int ver, hl, on, oe, os, osd, oco, ocl, ocd; string[] names; Node root; Node files; Dictionary<string, int> at = new Dictionary<string, int>();
    int U(int p, int n) { int v = 0; for (int i = 0; i < n; i++) v |= d[p + i] << (8 * i); return v; }
    int[] Arr(ref int p) { int n = d[p++] - 12, c = U(p, n); p += n; int w = d[p++] - 12; int[] a = new int[c]; for (int i = 0; i < c; i++) a[i] = U(p + i * w, w); p += c * w; return a; }
    Node Val(int p) {
        int t = d[p]; Node n = new Node();
        if (t == 0x20 || t == 0x21) {
            p++; if (t == 0x21) n.keys = new List<int>(Arr(ref p));
            int[] o = Arr(ref p); n.list = new List<Node>(); foreach (int x in o) n.list.Add(Val(p + x)); return n;
        }
        int len; if (t >= 1 && t <= 4 || t == 0x1D) len = 1; else if (t >= 5 && t <= 12) len = t - 3; else if (t >= 0x15 && t <= 0x18) len = t - 0x13; else if (t == 0x1E) len = 5; else if (t == 0x1F) len = 9; else throw new InvalidDataException("목록에 모르는 값이 있습니다");
        n.raw = new byte[len]; Buffer.BlockCopy(d, p, n.raw, 0, len); return n;
    }
    static long Num(Node n) { int t = n.raw[0]; if (t == 4) return 0; if (t < 5 || t > 12) throw new InvalidDataException("목록 값이 숫자가 아닙니다"); long v = 0; int c = t - 4; for (int i = 0; i < c; i++) v |= (long)n.raw[1 + i] << (8 * i); if (c < 8 && (n.raw[c] & 128) != 0) v -= 1L << (8 * c); return v; }
    static Node Num(long v) { if (v == 0) return new Node { raw = new byte[] { 4 } }; int n = 1; while (n < 8 && !(v >= -(1L << (8 * n - 1)) && v < (1L << (8 * n - 1)))) n++; byte[] r = new byte[n + 1]; r[0] = (byte)(4 + n); for (int i = 0; i < n; i++) r[1 + i] = (byte)(v >> (8 * i)); return new Node { raw = r }; }
    static int UL(int v) { int n = 1; while (n < 4 && (v >> (8 * n)) != 0) n++; return n; }
    static void PutArr(MemoryStream m, IList<int> a) { int c = UL(a.Count), mx = 0; foreach (int x in a) mx = Math.Max(mx, x); int w = a.Count > 0 ? UL(mx) : 1; m.WriteByte((byte)(12 + c)); for (int i = 0; i < c; i++) m.WriteByte((byte)(a.Count >> (8 * i))); m.WriteByte((byte)(12 + w)); foreach (int x in a) for (int i = 0; i < w; i++) m.WriteByte((byte)(x >> (8 * i))); }
    static byte[] Enc(Node n) {
        if (n.raw != null) return n.raw;
        MemoryStream b = new MemoryStream(), h = new MemoryStream(); List<int> off = new List<int>(); foreach (Node x in n.list) { off.Add((int)b.Length); byte[] e = Enc(x); b.Write(e, 0, e.Length); }
        h.WriteByte((byte)(n.keys != null ? 0x21 : 0x20)); if (n.keys != null) PutArr(h, n.keys); PutArr(h, off); b.WriteTo(h); return h.ToArray();
    }
    public KoIndex(byte[] data) {
        d = data; if (d.Length < 44 || d[0] != 'P' || d[1] != 'S' || d[2] != 'B') throw new InvalidDataException("목록 형식이 다릅니다");
        ver = BitConverter.ToUInt16(d, 4); if (ver < 2 || ver > 3 || BitConverter.ToUInt16(d, 6) != 0) throw new InvalidDataException("목록 형식이 다릅니다");
        hl = BitConverter.ToInt32(d, 8); on = BitConverter.ToInt32(d, 12); os = BitConverter.ToInt32(d, 16); osd = BitConverter.ToInt32(d, 20); oco = BitConverter.ToInt32(d, 24); ocl = BitConverter.ToInt32(d, 28); ocd = BitConverter.ToInt32(d, 32); oe = BitConverter.ToInt32(d, 36);
        int p = on; int[] cs = Arr(ref p), nm = Arr(ref p), ix = Arr(ref p); names = new string[ix.Length];
        for (int i = 0; i < ix.Length; i++) { List<byte> b = new List<byte>(); int c = nm[ix[i]]; while (c != 0) { int q = nm[c]; b.Add((byte)(c - cs[q])); c = q; } b.Reverse(); names[i] = Encoding.UTF8.GetString(b.ToArray()); }
        root = Val(oe); int f = root.keys.FindIndex(k => names[k] == "file_info"); if (f < 0) throw new InvalidDataException("목록에 file_info가 없습니다"); files = root.list[f];
        for (int i = 0; i < files.keys.Count; i++) at[names[files.keys[i]]] = i;
        if (on > oe || oe > os || os > osd || osd > oco) throw new InvalidDataException("목록 배치가 다릅니다");
    }
    public int Count { get { return files.keys.Count; } }
    public bool Has(string n) { return at.ContainsKey(n); }
    public long[] Get(string n) { Node x = files.list[at[n]]; return new long[] { Num(x.list[0]), Num(x.list[1]) }; }
    public void Set(string n, long off, long len) { files.list[at[n]] = new Node { list = new List<Node> { Num(off), Num(len) } }; }
    public byte[] Save() {
        // 이름표와 값 뒤의 부분은 그대로 옮기고 값 부분만 새로 쓴다.
        byte[] e = Enc(root); int shift = e.Length - (os - oe); int pad = 0; while (((shift + pad) & 15) != 0) pad++; shift += pad;
        byte[] r = new byte[d.Length + shift]; Buffer.BlockCopy(d, 0, r, 0, oe); Buffer.BlockCopy(e, 0, r, oe, e.Length); Buffer.BlockCopy(d, os, r, os + shift, d.Length - os);
        foreach (int q in new int[] { 16, 20, 24, 28, 32 }) Buffer.BlockCopy(BitConverter.GetBytes(BitConverter.ToInt32(d, q) + shift), 0, r, q, 4);
        if (ver == 3) { uint s1 = 1, s2 = 0; for (int i = 8; i < 40; i++) { s1 = (s1 + r[i]) % 65521; s2 = (s2 + s1) % 65521; } Buffer.BlockCopy(BitConverter.GetBytes(s2 << 16 | s1), 0, r, 40, 4); }
        return r;
    }
}
public class KoItem { public string name, key, delta, baseSha, newSha; public int state; public string[] alt; }   // alt: 다른 상점판의 {delta, baseSha, newSha}를 이어 붙인 것   // state 0 원본, 1 한글, 2 다름, 3 없음
public static class KoM2 {
    public static int Done; public static Task Work; public static string Fail = "";
    static readonly object IO = new object(), ZIPL = new object();
    static string Sha(byte[] b) { using (SHA256 s = new SHA256CryptoServiceProvider()) return BitConverter.ToString(s.ComputeHash(b)).Replace("-", "").ToLowerInvariant(); }
    static byte[] ReadAt(FileStream f, long off, long len) {
        if (off < 0 || len <= 0 || len > int.MaxValue || off + len > f.Length) throw new InvalidDataException("목록이 가리키는 자리가 파일 밖입니다");
        byte[] b = new byte[len]; lock (IO) { f.Position = off; int p = 0; while (p < b.Length) { int r = f.Read(b, p, b.Length - p); if (r <= 0) throw new IOException("파일을 읽지 못했습니다"); p += r; } } return b;
    }
    static byte[] Delta(byte[] src, byte[] d) {
        if (d[0] != 'B' || d[1] != '4' || d[2] != 'K' || d[3] != '1') throw new InvalidDataException("차분이 손상됐습니다");
        byte[] o = new byte[BitConverter.ToUInt32(d, 4)]; int p = 8, w = 0;
        while (p < d.Length) { byte c = d[p++]; if (c == 'C') { int s = (int)BitConverter.ToUInt32(d, p), n = (int)BitConverter.ToUInt32(d, p + 4); p += 8; Buffer.BlockCopy(src, s, o, w, n); w += n; } else if (c == 'L') { int n = (int)BitConverter.ToUInt32(d, p); p += 4; Buffer.BlockCopy(d, p, o, w, n); p += n; w += n; } else throw new InvalidDataException("차분이 손상됐습니다"); }
        if (w != o.Length) throw new InvalidDataException("차분 크기가 다릅니다"); return o;
    }
    static byte[] Entry(ZipArchive z, string n) { lock (ZIPL) { ZipArchiveEntry e = z.GetEntry(n); if (e == null) throw new IOException("data.zip에 " + n + " 이(가) 없습니다"); byte[] b = new byte[e.Length]; using (Stream s = e.Open()) { int p = 0; while (p < b.Length) { int r = s.Read(b, p, b.Length - p); if (r <= 0) throw new IOException("data.zip이 잘렸습니다"); p += r; } } return b; } }
    static void Run(Action a) { Done = 0; Fail = ""; Work = Task.Factory.StartNew(() => { try { a(); } catch (AggregateException x) { Fail = x.Flatten().InnerExceptions[0].Message; } catch (Exception x) { Fail = x.Message; } }, TaskCreationOptions.LongRunning); }
    static ParallelOptions Par { get { return new ParallelOptions { MaxDegreeOfParallelism = Math.Max(1, Math.Min(IntPtr.Size == 8 ? 4 : 1, Environment.ProcessorCount)) }; } }
    public static void StartScan(string bin, KoIndex ix, KoItem[] it) {
        Run(() => { using (FileStream f = new FileStream(bin, FileMode.Open, FileAccess.Read, FileShare.ReadWrite, 1 << 16))
            Parallel.ForEach(it, Par, x => {
                if (!ix.Has(x.name)) x.state = 3;
                else { string h = ""; try { long[] a = ix.Get(x.name); h = Sha(KoMdf.Unpack(ReadAt(f, a[0], a[1]), x.key)); } catch (InvalidDataException) { } for (int i = 0; x.alt != null && i + 2 < x.alt.Length && h != x.baseSha && h != x.newSha; i += 3) if (h == x.alt[i + 1] || h == x.alt[i + 2]) { x.delta = x.alt[i]; x.baseSha = x.alt[i + 1]; x.newSha = x.alt[i + 2]; }
                    x.state = h == x.baseSha ? 0 : h == x.newSha ? 1 : 2; }
                Interlocked.Increment(ref Done);
            }); });
    }
    // 원본 끝(baseLen) 뒤에 한글 파일을 덧붙이고 ix의 위치를 바꾼다.
    public static void StartBuild(string bin, long baseLen, KoIndex ix, KoItem[] it, ZipArchive z) {
        Run(() => { using (FileStream f = new FileStream(bin, FileMode.Open, FileAccess.ReadWrite, FileShare.Read, 1 << 16)) {
            if (f.Length != baseLen) throw new IOException("alldata.bin 크기가 바뀌었습니다"); long end = baseLen;
            Parallel.ForEach(it, Par, (x, st) => {
                long[] a; lock (IO) a = ix.Get(x.name);
                byte[] src = KoMdf.Unpack(ReadAt(f, a[0], a[1]), x.key); if (Sha(src) != x.baseSha) throw new IOException("원본 파일이 다릅니다: " + x.name);
                byte[] n = Delta(src, Entry(z, x.delta)); src = null; if (Sha(n) != x.newSha) throw new IOException("만든 파일이 예상과 다릅니다: " + x.name);
                byte[] p = KoMdf.Pack(n, x.key); n = null;
                lock (IO) { long o = (end + 2047) / 2048 * 2048; f.Position = end; if (o > end) f.Write(new byte[o - end], 0, (int)(o - end)); f.Write(p, 0, p.Length); end = o + p.Length; ix.Set(x.name, o, p.Length); }
                Interlocked.Increment(ref Done);
            });
            long e2 = (end + 2047) / 2048 * 2048; f.Position = end; if (e2 > end) f.Write(new byte[e2 - end], 0, (int)(e2 - end)); f.Flush(true);
        } });
    }
    public static void Cut(string bin, long len) { using (FileStream f = new FileStream(bin, FileMode.Open, FileAccess.ReadWrite, FileShare.Read)) { if (f.Length < len) throw new IOException("alldata.bin이 원본보다 작습니다"); f.SetLength(len); f.Flush(true); } }
}
'@

function Get-Sha([string]$p) { (Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash.ToLowerInvariant() }
function Wait-Work([string]$label, [int]$total) {
    $last = -1
    while (-not [KoM2]::Work.IsCompleted) {
        $q = [int][Math]::Floor(10 * [KoM2]::Done / $total)
        if ($q -ne $last) { Write-Host "$label $($q * 10)%"; $last = $q }
        Start-Sleep -Milliseconds 300
    }
    if ([KoM2]::Fail) { throw [KoM2]::Fail }
}
function Test-Root([string]$g) { $g -and [IO.File]::Exists([IO.Path]::Combine($g, 'windata\alldata.bin')) -and [IO.File]::Exists([IO.Path]::Combine($g, 'windata\alldata.psb.m')) }
function Find-Game([string]$given) {
    $g = $given
    if (-not $g) {
        Write-Host '게임이 설치된 폴더(windata 폴더가 있는 폴더)의 경로를 붙여 넣으세요.'
        $g = Read-Host '게임 폴더 경로'
    }
    $g = $g.Trim().Trim('"')
    if ($g.Length -gt 3) { $g = $g.TrimEnd('\', '/') }
    if (Test-Root $g) { return $g }
    throw "게임 폴더가 아닙니다. windata\alldata.bin과 windata\alldata.psb.m이 있는 폴더를 지정하세요: $g"
}
function Save-Text([string]$p, [string]$t) { [IO.File]::WriteAllText($p, $t, (New-Object Text.UTF8Encoding $false)) }

$zip = $null
try {
    $zipPath = [IO.Path]::Combine($PSScriptRoot, 'data.zip')
    if (-not [IO.File]::Exists($zipPath)) { throw 'data.zip이 없습니다. ZIP 압축을 전부 푼 뒤 다시 실행하세요.' }
    $zip = [IO.Compression.ZipFile]::OpenRead($zipPath)
    $reader = New-Object IO.StreamReader($zip.GetEntry('manifest.json').Open(), [Text.Encoding]::UTF8)
    $manifest = $reader.ReadToEnd() | ConvertFrom-Json
    $reader.Dispose()
    Write-Host "== $($manifest.title) $($manifest.version) =="
    $root = Find-Game $GameDir
    Write-Host "게임 폴더: $root"
    foreach ($e in [IO.Directory]::GetFiles($root, '*.exe')) {
        foreach ($pr in @(Get-Process -Name ([IO.Path]::GetFileNameWithoutExtension($e)) -ErrorAction SilentlyContinue)) {
            $pp = ''; try { $pp = $pr.Path } catch {}
            if (-not $pp -or $pp -eq $e) { throw '게임이 실행 중입니다. 게임을 종료한 뒤 다시 실행하세요.' }
        }
    }
    $bin = [IO.Path]::Combine($root, 'windata\alldata.bin')
    $idx = [IO.Path]::Combine($root, 'windata\alldata.psb.m')
    $backup = [IO.Path]::Combine($root, '_ko_patch_backup')
    $bidx = [IO.Path]::Combine($backup, 'alldata.psb.m')
    $sf = [IO.Path]::Combine($backup, 'state.json')
    $cur = Get-Sha $idx
    $len = (New-Object IO.FileInfo $bin).Length

    # 이 설치기가 남긴 기록으로 상태를 가린다.  none 기록 없음 / installed 설치됨 / half 설치 도중 끊김 / changed 설치 뒤 게임 파일이 바뀜
    $st = $null; $state = 'none'
    if ([IO.File]::Exists($sf) -and [IO.File]::Exists($bidx)) {
        $st = [IO.File]::ReadAllText($sf) | ConvertFrom-Json
        if ((Get-Sha $bidx) -ne $st.orig_index_sha256) { throw "백업한 원본 목록이 손상됐습니다. $($manifest.repair)" }
        if ($cur -eq $st.new_index_sha256 -and $len -eq $st.new_len) { $state = 'installed' }
        elseif ($cur -eq $st.orig_index_sha256 -and $len -ge $st.orig_len) { $state = 'half' }
        elseif (-not $st.new_index_sha256 -and $len -ge $st.orig_len) { $state = 'half' }
        else { $state = 'changed' }
    }
    $items = @(foreach ($f in $manifest.files) { $x = New-Object KoItem; $x.name = $f.name; $x.key = $f.key; $x.delta = $f.delta; $x.baseSha = $f.base_sha256; $x.newSha = $f.new_sha256; if ($f.PSObject.Properties['alt']) { $x.alt = [string[]]@($f.alt | ForEach-Object { $_.delta; $_.base_sha256; $_.new_sha256 }) }; $x })
    $n = $items.Count
    $changedMsg = "설치한 뒤 게임 파일이 바뀌었습니다(게임 업데이트나 파일 복구). 아무것도 바꾸지 않았습니다. $($manifest.repair) 그런 다음 게임 폴더의 _ko_patch_backup 폴더를 지우고 다시 설치하세요."

    if ($Mode -eq 'Restore') {
        if ($state -eq 'none') {
            if ([IO.Directory]::Exists($backup)) { throw "원본 기록이 없어 되돌릴 수 없습니다. $($manifest.repair)" }
            Write-Host '이 설치기로 설치한 한글패치가 없습니다. 바꾼 것이 없습니다.'; return
        }
        if ($state -eq 'changed') { throw $changedMsg }
        [IO.File]::Copy($bidx, $idx, $true)
        [KoM2]::Cut($bin, [long]$st.orig_len)
        if ((Get-Sha $idx) -ne $st.orig_index_sha256) { throw '원본 목록을 되돌리지 못했습니다. 다시 실행하세요.' }
        [IO.File]::Delete($sf); [IO.File]::Delete($bidx)
        if (-not [IO.Directory]::GetFileSystemEntries($backup).Length) { [IO.Directory]::Delete($backup) }
        Write-Host '원상복구 완료. 게임 파일이 설치 전과 같은 상태가 됐습니다.'
        return
    }

    if ($Mode -eq 'Install') {
        if ($state -eq 'changed') { throw $changedMsg }
        if ($state -eq 'installed' -and $st.patch -eq $manifest.id) { Write-Host '이미 설치되어 있습니다.'; return }
    }
    $useIdx = $idx
    if ($Mode -eq 'Install' -and $st) { $useIdx = $bidx }   # 이전 판이나 끊긴 설치: 원본 목록에서 다시 시작한다
    try { $index = New-Object KoIndex (, [KoMdf]::Unpack([IO.File]::ReadAllBytes($useIdx), 'alldata.psb.m')) }
    catch { throw "게임의 파일 목록(alldata.psb.m)을 읽지 못했습니다. 이 패치가 모르는 버전입니다. 아무것도 바꾸지 않았습니다." }
    Write-Host "바꿀 파일 $($n)개의 내용을 확인합니다."
    [KoM2]::StartScan($bin, $index, $items); Wait-Work '확인' $n
    $nO = @($items | Where-Object { $_.state -eq 0 }).Count; $nK = @($items | Where-Object { $_.state -eq 1 }).Count
    $bad = @($items | Where-Object { $_.state -ge 2 })

    if ($Mode -eq 'Check') {
        Write-Host "파일 $($n)개: 원본 $nO, 한글패치 적용 $nK, 알 수 없음 $($bad.Count)"
        switch ($state) {
            'installed' { if ($nK -eq $n) { Write-Host '상태: 한글패치가 설치되어 있습니다.' } else { Write-Host '상태: 다른 판의 한글패치가 설치되어 있습니다. [설치]를 누르면 이 판으로 바꿉니다.' } }
            'half' { Write-Host '상태: 설치가 중간에 끊겼습니다. [설치]를 다시 누르거나 [원상복구]를 누르세요.' }
            'changed' { Write-Host "상태: $changedMsg" }
            default { if ($nO -eq $n) { Write-Host '상태: 원본입니다. 설치할 수 있습니다.' } elseif ($nK -eq $n) { Write-Host '상태: 같은 한글 파일이 이미 들어 있습니다(이 설치기의 기록은 없음).' } else { Write-Host '상태: 이 패치가 모르는 버전입니다. 설치할 수 없습니다.' } }
        }
        foreach ($x in ($bad | Select-Object -First 10)) { Write-Host "  알 수 없는 파일: $($x.name)" }
        return
    }

    # 설치
    if ($nK -eq $n) { Write-Host '같은 한글 파일이 이미 들어 있습니다. 바꾼 것이 없습니다.'; return }
    if ($nO -ne $n) {
        foreach ($x in ($items | Where-Object { $_.state -ne 0 } | Select-Object -First 10)) { Write-Host "  이 패치가 만들어진 원본과 다른 파일: $($x.name)" }
        throw "게임 버전이 다르거나 다른 모드가 적용된 파일이 $($n - $nO)개 있습니다. 아무것도 바꾸지 않았습니다."
    }
    $free = -1; try { $free = (New-Object IO.DriveInfo ([IO.Path]::GetPathRoot($root))).AvailableFreeSpace } catch {}
    if ($free -ge 0 -and $free -lt [long]$manifest.need_bytes) { throw "게임이 있는 드라이브의 여유 공간이 모자랍니다. $([Math]::Ceiling($manifest.need_bytes / 1GB))GB 이상 비운 뒤 다시 실행하세요. 아무것도 바꾸지 않았습니다." }
    if ($st) { $origLen = [long]$st.orig_len; $origSha = [string]$st.orig_index_sha256 } else { $origLen = $len; $origSha = $cur }
    try {
        if ($st) { [IO.File]::Copy($bidx, $idx, $true) }
        else { [void][IO.Directory]::CreateDirectory($backup); [IO.File]::Copy($idx, $bidx, $true) }
        Save-Text $sf (@{ patch = ''; orig_len = $origLen; orig_index_sha256 = $origSha; new_len = 0; new_index_sha256 = '' } | ConvertTo-Json)
        [KoM2]::Cut($bin, $origLen)
        Write-Host '한글 파일을 만들어 넣습니다. 1~3분쯤 걸립니다.'
        [KoM2]::StartBuild($bin, $origLen, $index, $items, $zip); Wait-Work '설치' $n
        $raw = $index.Save()
        $tmp = $idx + '.kotmp'
        [IO.File]::WriteAllBytes($tmp, [KoMdf]::Pack($raw, 'alldata.psb.m'))
        $index2 = New-Object KoIndex (, [KoMdf]::Unpack([IO.File]::ReadAllBytes($tmp), 'alldata.psb.m'))
        [KoM2]::StartScan($bin, $index2, $items); Wait-Work '검사' $n
        if ($index2.Count -ne $index.Count -or @($items | Where-Object { $_.state -ne 1 }).Count) { throw '넣은 파일을 다시 읽어 보니 예상과 다릅니다.' }
        $newSha = Get-Sha $tmp
        Save-Text $sf (@{ patch = $manifest.id; orig_len = $origLen; orig_index_sha256 = $origSha; new_len = (New-Object IO.FileInfo $bin).Length; new_index_sha256 = $newSha } | ConvertTo-Json)
        [IO.File]::Copy($tmp, $idx, $true); [IO.File]::Delete($tmp)
    } catch {
        $err = $_.Exception; while ($err.InnerException) { $err = $err.InnerException }
        Write-Host '설치 중 오류가 나서 되돌립니다.'
        try {
            if ([IO.File]::Exists($idx + '.kotmp')) { [IO.File]::Delete($idx + '.kotmp') }
            if ([IO.File]::Exists($bidx) -and (Get-Sha $idx) -ne $origSha) { [IO.File]::Copy($bidx, $idx, $true) }
            if ((New-Object IO.FileInfo $bin).Length -gt $origLen) { [KoM2]::Cut($bin, $origLen) }
            if ([IO.Directory]::Exists($backup)) { foreach ($t in $sf, $bidx) { if ([IO.File]::Exists($t)) { [IO.File]::Delete($t) } }; if (-not [IO.Directory]::GetFileSystemEntries($backup).Length) { [IO.Directory]::Delete($backup) } }
            Write-Host '원래 상태로 되돌렸습니다.'
        } catch { Write-Host '되돌리는 중에도 오류가 났습니다. 게임과 설치 창을 닫고 [원상복구]를 누르세요.' }
        if ($err -is [UnauthorizedAccessException]) { throw "게임 폴더에 쓸 권한이 없습니다. 설치.cmd를 마우스 오른쪽 버튼으로 눌러 '관리자 권한으로 실행'하세요." }
        throw $err.Message
    }
    Write-Host "설치 완료 (파일 $($n)개). 되돌릴 때 쓸 원본 목록은 $backup 에 보관했습니다."
} catch {
    Write-Host ''
    $err = $_.Exception; while ($err.InnerException) { $err = $err.InnerException }
    Write-Host "오류: $($err.Message)" -ForegroundColor Red
    exit 1
} finally {
    if ($zip) { $zip.Dispose() }
}
