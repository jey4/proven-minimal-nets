module
public import Net.CertsLoader

@[expose] public section

namespace Net
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
load_certificate_task sumhigh 6 1
end Net
