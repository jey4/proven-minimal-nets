module
public import Net.CertsLoader

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
load_certificate_task gt2 6 2
end Net
