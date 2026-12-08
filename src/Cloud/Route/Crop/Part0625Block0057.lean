import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L8769S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 8769 4 0,.corner [1,72057594037927936,7,0,2,7,1,3,11,5,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-5092999761835310]⟩
def localLedger : Ledger := fun key => if key = (625,8769,4,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-5092999761835310),(4079545190056917,5439393586742556),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8769S4O0
namespace FifthStrict.CloudRoute.Crop.P625L8775S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,2,7,8,1,3,5,4,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0],.land 625 8775 0 0,.corner [1,72057594037927936,7,0,9,7,8,1,3,4,0] [0]],[0,1,-9,-3334227374044791,2,-5,-6709093069399150]⟩
def localLedger : Ledger := fun key => if key = (625,8775,0,0) then some [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6709093069399150),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-3334227374044791,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8775S0O0
namespace FifthStrict.CloudRoute.Crop.P625L8785S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,7,1,4,0] [0],.corner [1,72057594037927936,5,0,9,7,1,5,0] [0],.land 625 8785 0 0],[0,1,-1,68384298269608258,2,-9,-3334241064987658]⟩
def localLedger : Ledger := fun key => if key = (625,8785,0,0) then some [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-3334241064987658,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8785S0O0
namespace FifthStrict.CloudRoute.Crop.P625L8785S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(0,1359848396685639),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,7,1,5,0] [0],.corner [1,72057594037927936,5,0,9,7,1,4,0] [0],.corner [2,55300127354105600,5,0,6,7,1,5,0,16757466683822336,6,0,9,7,8,1,4,0] [0],.corner [2,49255438145390336,5,0,6,7,1,5,0,22802155892537600,6,0,9,7,8,1,4,0] [0],.corner [1,72057594037927936,8,0,9,7,8,1,3,5,4,2,2,6,1,1,8,1,0,0] [0],.corner [1,72057594037927936,7,0,9,7,8,1,3,4,0] [0],.corner [1,72057594037927936,7,0,9,7,8,1,3,4,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,9,7,1,5,0] [0]],[0,1,2,3,4,5,-5,-7534522176590841,-2,311708600948753149,-6,9348957727213768,-1,67205258644270184,1,0,4,5,-5,-7534522176590841,0,-2,312592880667756704,-6,9348957727213768,-1,67205258644270184,-2,312150740808254927,-6,9178976677628063,6,-3,8842797190035550,7,-1,68384298269608258]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L8785S1O0
namespace FifthStrict.CloudRoute.Crop.P625L8797S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(318340698841279812,320109258279286922),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,3,5,1,2,0] [0],.land 625 8797 0 0],[0,1,-9,-4253379632073792]⟩
def localLedger : Ledger := fun key => if key = (625,8797,0,0) then some [(66026219018932111,70742377520284405),(318340698841279812,320109258279286922),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4253379632073792,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8797S0O0
namespace FifthStrict.CloudRoute.Crop.P625L8992S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,3,5,0] [0],.land 625 8992 9 0],[0,1,-5,-7372751436823811]⟩
def localLedger : Ledger := fun key => if key = (625,8992,9,0) then some [(68384298269608258,70742377520284405),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7372751436823811,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L8992S9O0
namespace FifthStrict.CloudRoute.Crop.P625L9384S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(311266461089251372,314803579965265592),(10611356628042660,11053496487544437),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,8,1,3,11,4,2,3,7,1,1,1,1,0,0] [6,0,0],.corner [2,35333478803014912,6,1,11,4,0,9,2,0,36724115234913024,8,8,1,11,4,0,9,6,7,0] [0]],[0,1,-2,313035020527258482]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L9384S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9386S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(314803579965265592,318340698841279812),(10611356628042660,11053496487544437),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3739583090885507,4079545190056917),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,3,11,5,12,1,3,0] [0],.land 625 9386 0 0],[0,1,-5,-8350480033622184]⟩
def localLedger : Ledger := fun key => if key = (625,9386,0,0) then some [(70152857707615368,70742377520284405),(314803579965265592,318340698841279812),(10611356628042660,11053496487544437),(17678029156913308,19037877553598947),(-8350480033622184,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3739583090885507,4079545190056917),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9386S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,10,11,1,3,5,4,2,1,5,1,1,10,1,0,0] [0],.land 625 9528 0 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-9,-2188090091916615,2,-7,-1875360854367947]⟩
def localLedger : Ledger := fun key => if key = (625,9528,0,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1875360854367947),(2719696793371278,5439393586742556),(-2188090091916615,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9528S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,11,1,5,2,2,5,1,1,11,1,0,0] [0],.land 625 9528 1 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-9,-2270219175873224,2,-7,-2342769643854370]⟩
def localLedger : Ledger := fun key => if key = (625,9528,1,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-2342769643854370),(2719696793371278,5439393586742556),(-2270219175873224,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9528S1O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,11,1,5,2,2,5,1,1,11,1,0,0] [0],.land 625 9528 2 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-9,-1902854429373119,2,-7,-2783878132092890]⟩
def localLedger : Ledger := fun key => if key = (625,9528,2,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2783878132092890),(2719696793371278,5439393586742556),(-1902854429373119,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9528S2O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,5,4,2,0,3,1,1,9,1,0,0] [0],.land 625 9528 3 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-9,-3781507595212659,2,-7,-1460858191576051]⟩
def localLedger : Ledger := fun key => if key = (625,9528,3,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1460858191576051),(0,2719696793371278),(-3781507595212659,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9528S3O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,3,0] [0],.land 625 9528 4 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-9,-3900393257888015,2,-7,-1993182226379363]⟩
def localLedger : Ledger := fun key => if key = (625,9528,4,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1993182226379363),(0,2719696793371278),(-3900393257888015,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9528S4O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,5,1,3,0] [0],.land 625 9528 5 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-9,-3571921597769882,2,-7,-2495871134482696]⟩
def localLedger : Ledger := fun key => if key = (625,9528,5,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2495871134482696),(0,2719696793371278),(-3571921597769882,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9528S5O0
namespace FifthStrict.CloudRoute.Crop.P625L9562S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,11,4,2,2,6,1,1,7,1,0,0] [0],.corner [1,72057594037927936,9,0,9,2,7,10,1,3,5,4,2,0,4,1,1,9,1,0,2,2,5,1,1,5,1,0,0] [0],.land 625 9562 0 0],[0,1,2,-9,-3892214000388770,-7,-6275046945952288]⟩
def localLedger : Ledger := fun key => if key = (625,9562,0,0) then some [(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-6275046945952288,-4305441243766195),(0,2719696793371278),(-3892214000388770,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9562S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9562S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(0,2719696793371278),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 9562 3 0,.corner [1,72057594037927936,6,0,2,10,1,8,5,0] [0]],[0,1,-7,-1774721615654875]⟩
def localLedger : Ledger := fun key => if key = (625,9562,3,0) then some [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L9562S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0057 : List (Ledger × CropRoute.Packet × Box) := [(P625L8769S4O0.localLedger,P625L8769S4O0.packet,P625L8769S4O0.box),(P625L8775S0O0.localLedger,P625L8775S0O0.packet,P625L8775S0O0.box),(P625L8785S0O0.localLedger,P625L8785S0O0.packet,P625L8785S0O0.box),(P625L8785S1O0.localLedger,P625L8785S1O0.packet,P625L8785S1O0.box),(P625L8797S0O0.localLedger,P625L8797S0O0.packet,P625L8797S0O0.box),(P625L8992S9O0.localLedger,P625L8992S9O0.packet,P625L8992S9O0.box),(P625L9384S0O0.localLedger,P625L9384S0O0.packet,P625L9384S0O0.box),(P625L9386S0O0.localLedger,P625L9386S0O0.packet,P625L9386S0O0.box),(P625L9528S0O0.localLedger,P625L9528S0O0.packet,P625L9528S0O0.box),(P625L9528S1O0.localLedger,P625L9528S1O0.packet,P625L9528S1O0.box),(P625L9528S2O0.localLedger,P625L9528S2O0.packet,P625L9528S2O0.box),(P625L9528S3O0.localLedger,P625L9528S3O0.packet,P625L9528S3O0.box),(P625L9528S4O0.localLedger,P625L9528S4O0.packet,P625L9528S4O0.box),(P625L9528S5O0.localLedger,P625L9528S5O0.packet,P625L9528S5O0.box),(P625L9562S0O0.localLedger,P625L9562S0O0.packet,P625L9562S0O0.box),(P625L9562S3O0.localLedger,P625L9562S3O0.packet,P625L9562S3O0.box)]
private theorem batchOK_Part0625Block0057 : CropRoute.batchPackets batchRows_Part0625Block0057 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L8769S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8769S4O0
namespace FifthStrict.CloudRoute.Crop.P625L8775S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8775S0O0
namespace FifthStrict.CloudRoute.Crop.P625L8785S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8785S0O0
namespace FifthStrict.CloudRoute.Crop.P625L8785S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8785S1O0
namespace FifthStrict.CloudRoute.Crop.P625L8797S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8797S0O0
namespace FifthStrict.CloudRoute.Crop.P625L8992S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L8992S9O0
namespace FifthStrict.CloudRoute.Crop.P625L9384S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9384S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9386S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9386S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9528S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9528S1O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9528S2O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9528S3O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9528S4O0
namespace FifthStrict.CloudRoute.Crop.P625L9528S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9528S5O0
namespace FifthStrict.CloudRoute.Crop.P625L9562S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9562S0O0
namespace FifthStrict.CloudRoute.Crop.P625L9562S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0057 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0057 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L9562S3O0
