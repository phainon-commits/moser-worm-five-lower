import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0099B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR00L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR00LL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR00LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 12]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR00LR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR00LRL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR00LRR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR01L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR01LL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR01LLL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01LLR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01LR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR01LRL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR01LRR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR02L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR02LL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR02LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(0,2152720621883097)]
def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 12]⟩,.terminal⟩] .done
def boxR02LLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR02LR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR02LRL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(0,2152720621883097)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR02LRR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]
def boxR03L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]
def boxR03LL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]
def boxR03LLL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03LLR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(0,2152720621883097)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03LR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]
def boxR03LRL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def boxR03LRR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(-1359848396685640,0),(0,2152720621883097)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR04 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR04L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR04LL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def boxR04LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(0,2152720621883097)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR04LLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04LR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(0,2152720621883097)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]
def boxR05L : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def boxR05LL : Box := [(70742377520284405,75458536021636699),(99039328528398163,106113566280426603),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨29992007836292608,[2, 1, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨42065586201635328,[5, 1, 11, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05LR : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def boxR05LRL : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR05LRR : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(0,3537118876014220),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def boxR05R : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(0,2152720621883097)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR06 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(0,3537118876014220),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,0),(-1359848396685640,0),(0,2152720621883097)]
def boxR06L : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(0,3537118876014220),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(0,3537118876014220),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0),(-1359848396685640,0),(0,2152720621883097)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LRL,boxR00LRL),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R),(ruleR02LLL,boxR02LLL),(ruleR02LRL,boxR02LRL),(ruleR02LRR,boxR02LRR),(ruleR02R,boxR02R),(ruleR03LLL,boxR03LLL),(ruleR03LLR,boxR03LLR),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05LRL,boxR05LRL),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((99,148,0,0),boxR00),((99,148,1,0),boxR01),((99,159,0,0),boxR02),((99,159,1,0),boxR03),((99,159,2,0),boxR04),((99,177,0,0),boxR05),((99,177,1,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((99,148,0,0),boxR00LLR),((99,148,1,0),boxR01LRL),((99,159,0,0),boxR02LLR),((99,159,1,0),boxR03LRL),((99,177,0,0),boxR05LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 99 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 99 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 99 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 99 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (99,148,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(99,148,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (99,148,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (99,148,1,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(99,148,1,0),boxR01LRL,exactR01LRL,hit⟩
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (99,148,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)
theorem exactR02LLR : native3View.lookup (99,159,0,0) = some boxR02LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(99,159,0,0),boxR02LLR,exactR02LLR,hit⟩
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (99,159,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem exactR03LRL : native3View.lookup (99,159,1,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(99,159,1,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (99,159,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (99,159,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)
theorem exactR05LRR : native3View.lookup (99,177,0,0) = some boxR05LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(99,177,0,0),boxR05LRR,exactR05LRR,hit⟩
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (99,177,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (99,177,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0099B000
