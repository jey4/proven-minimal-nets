module
public import Net.Certs.Tgt2_8_3_Data

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
check_certificate_chunk_task gt2 8 3 9730 9783
end Net
