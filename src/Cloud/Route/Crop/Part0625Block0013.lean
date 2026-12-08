import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L2026S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17168086008156193),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,7,3,4,0] [0],.land 625 2026 0 0],[0,1,-9,-4268333744564483]⟩
def localLedger : Ledger := fun key => if key = (625,2026,0,0) then some [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17168086008156193),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4268333744564483,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2026S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,10,1,3,4,1,6,0] [0],.land 625 2054 0 0,.corner [1,72057594037927936,7,0,9,2,10,1,3,5,1,6,0] [0]],[0,1,2,-7,-8863321136149520,-7,-10400615861753185]⟩
def localLedger : Ledger := fun key => if key = (625,2054,0,0) then some [(58951981266903670,61310060517579817),(309940041510746038,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16488161809813373),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10400615861753185,-8863321136149520),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,2,1,3,4,12,2,0,3,1,1,7,1,0,0] [0],.land 625 2054 1 0,.corner [1,72057594037927936,9,0,7,2,1,3,11,4,5,12,2,0,4,1,1,7,1,0,2,1,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,5,0,7,2,3,5,0] [0]],[0,1,2,-9,-100080792359278,3,-7,-9482757037537164,-7,-10370946867984009]⟩
def localLedger : Ledger := fun key => if key = (625,2054,1,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-10370946867984009,-9482757037537164),(0,2719696793371278),(-2152720621883098,-100080792359278)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,1,3,4,12,2,0,3,1,1,9,1,0,0] [0],.land 625 2054 2 0,.corner [1,72057594037927936,7,0,9,2,1,3,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,-8687010615057518,-7,-10454654013250049]⟩
def localLedger : Ledger := fun key => if key = (625,2054,2,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10454654013250049,-8687010615057518),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S2O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,7,10,1,3,11,4,12,2,2,6,1,1,1,1,0,0] [0],.land 625 2054 3 0,.corner [1,72057594037927936,8,0,2,10,1,3,11,5,12,2,2,6,1,1,1,1,0,0] [0]],[0,1,2,-7,-8687009894481578,-7,-10454654733825989]⟩
def localLedger : Ledger := fun key => if key = (625,2054,3,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10454654733825989,-8687009894481578),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S3O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,1,3,4,12,2,0,3,1,1,9,1,0,0] [0],.land 625 2054 4 0,.corner [1,72057594037927936,7,0,9,2,1,3,5,12,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-7,-8712623486858300,-7,-10452454094904071]⟩
def localLedger : Ledger := fun key => if key = (625,2054,4,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10452454094904071,-8712623486858300),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S4O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,1,3,4,0] [0],.land 625 2054 5 0,.corner [1,72057594037927936,8,0,2,10,1,3,11,5,12,2,2,6,1,1,1,1,0,0] [0]],[0,1,2,-7,-8712622045706419,-7,-10452454815480011]⟩
def localLedger : Ledger := fun key => if key = (625,2054,5,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10452454815480011,-8712622045706419),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S5O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,10,1,3,11,4,2,0,3,1,1,7,1,0,0] [0],.land 625 2054 6 0,.corner [1,72057594037927936,8,0,9,2,10,1,3,11,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-7,-8816003075872634,-7,-10278006262617949]⟩
def localLedger : Ledger := fun key => if key = (625,2054,6,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10278006262617949,-8816003075872634),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S6O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,1,3,4,0] [0],.land 625 2054 7 0,.corner [1,72057594037927936,8,0,9,2,10,1,3,11,5,2,0,4,1,1,9,1,0,0] [0]],[0,1,2,-7,-8885656107997517,-7,-10266822924023263]⟩
def localLedger : Ledger := fun key => if key = (625,2054,7,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10266822924023263,-8885656107997517),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2054S7O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5650891632443131),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,1,3,4,12,2,0,3,1,1,7,1,0,0] [0],.land 625 2060 0 0,.corner [1,72057594037927936,6,0,2,1,3,5,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-7,-9211633854785997,-7,-10433607431183451]⟩
def localLedger : Ledger := fun key => if key = (625,2060,0,0) then some [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5650891632443131),(6799241983428195,8159090380113834),(-10433607431183451,-9211633854785997),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2060S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,7,10,3,4,1,5,0] [0],.land 625 2060 1 0],[0,1,-7,-10651453390630795]⟩
def localLedger : Ledger := fun key => if key = (625,2060,1,0) then some [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-10651453390630795,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2060S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 2060 10 0,.corner [1,72057594037927936,5,0,2,7,3,5,0] [0]],[0,1,-7,-8665009269869918]⟩
def localLedger : Ledger := fun key => if key = (625,2060,10,0) then some [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8665009269869918),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2060S10O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 2060 11 0,.corner [1,72057594037927936,7,0,2,7,3,11,4,12,1,3,0] [0],.corner [1,72057594037927936,5,0,2,7,3,5,0] [0]],[0,1,-9,-445540750847792,2,-7,-9377953590464640]⟩
def localLedger : Ledger := fun key => if key = (625,2060,11,0) then some [(56593902016227524,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-9377953590464640),(2719696793371278,5439393586742556),(-2152720621883098,-445540750847792)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2060S11O0
namespace FifthStrict.CloudRoute.Crop.P625L2072S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,5,0] [0],.land 625 2072 0 0],[0,1,-5,-6512777198474399]⟩
def localLedger : Ledger := fun key => if key = (625,2072,0,0) then some [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(0,7074237752028440),(2719696793371278,5439393586742556),(-6512777198474399,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2072S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2072S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,11,5,2,0,3,1,1,9,1,0,0] [0],.land 625 2072 1 0],[0,1,-5,-8331090055642518]⟩
def localLedger : Ledger := fun key => if key = (625,2072,1,0) then some [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8331090055642518,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2072S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2072S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,11,5,2,2,5,1,1,1,1,0,0] [0],.land 625 2072 8 0],[0,1,-5,-8596537261711318]⟩
def localLedger : Ledger := fun key => if key = (625,2072,8,0) then some [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8596537261711318,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L2072S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0013 : List (Ledger × CropRoute.Packet × Box) := [(P625L2026S0O0.localLedger,P625L2026S0O0.packet,P625L2026S0O0.box),(P625L2054S0O0.localLedger,P625L2054S0O0.packet,P625L2054S0O0.box),(P625L2054S1O0.localLedger,P625L2054S1O0.packet,P625L2054S1O0.box),(P625L2054S2O0.localLedger,P625L2054S2O0.packet,P625L2054S2O0.box),(P625L2054S3O0.localLedger,P625L2054S3O0.packet,P625L2054S3O0.box),(P625L2054S4O0.localLedger,P625L2054S4O0.packet,P625L2054S4O0.box),(P625L2054S5O0.localLedger,P625L2054S5O0.packet,P625L2054S5O0.box),(P625L2054S6O0.localLedger,P625L2054S6O0.packet,P625L2054S6O0.box),(P625L2054S7O0.localLedger,P625L2054S7O0.packet,P625L2054S7O0.box),(P625L2060S0O0.localLedger,P625L2060S0O0.packet,P625L2060S0O0.box),(P625L2060S1O0.localLedger,P625L2060S1O0.packet,P625L2060S1O0.box),(P625L2060S10O0.localLedger,P625L2060S10O0.packet,P625L2060S10O0.box),(P625L2060S11O0.localLedger,P625L2060S11O0.packet,P625L2060S11O0.box),(P625L2072S0O0.localLedger,P625L2072S0O0.packet,P625L2072S0O0.box),(P625L2072S1O0.localLedger,P625L2072S1O0.packet,P625L2072S1O0.box),(P625L2072S8O0.localLedger,P625L2072S8O0.packet,P625L2072S8O0.box)]
private theorem batchOK_Part0625Block0013 : CropRoute.batchPackets batchRows_Part0625Block0013 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L2026S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2026S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S2O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S3O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S4O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S5O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S6O0
namespace FifthStrict.CloudRoute.Crop.P625L2054S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2054S7O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2060S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2060S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2060S10O0
namespace FifthStrict.CloudRoute.Crop.P625L2060S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2060S11O0
namespace FifthStrict.CloudRoute.Crop.P625L2072S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2072S0O0
namespace FifthStrict.CloudRoute.Crop.P625L2072S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2072S1O0
namespace FifthStrict.CloudRoute.Crop.P625L2072S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0013 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0013 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L2072S8O0
