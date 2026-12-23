module
public import Image
public import ImageMop

@[expose] public section

/-- Writes the bytes of one image to stdout, so that `audit-verify.sh` can compare them with the committed binary:
`app` for `Image.bytes` (`demo/build/app.bin`), `app_mop` for `ImageMop.bytes` (`demo/build/app_mop.bin`). -/
def main : List String → IO UInt32
  | ["app"] => do (← IO.getStdout).write (ByteArray.mk (Image.bytes.map (·.toNat.toUInt8))); return 0
  | ["app_mop"] => do (← IO.getStdout).write (ByteArray.mk (ImageMop.bytes.map (·.toNat.toUInt8))); return 0
  | _ => do IO.eprintln "usage: dump_image app | app_mop"; return 1
