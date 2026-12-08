import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P369L531S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(59541501079572706,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,3,1,4,0] [0],.land 369 531 0 0],[0,1,-9,-3956500903485648]⟩
def localLedger : Ledger := fun key => if key = (369,531,0,0) then some [(59541501079572706,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-3956500903485648,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P369L531S0O0
namespace FifthStrict.CloudRoute.Crop.P369L531S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [6,49990624122556928,5,0,2,3,1,4,0,6314519149376000,5,0,7,8,1,4,0,2386490428309248,5,0,2,8,1,4,0,4539182232760320,5,0,9,8,1,4,0,954481089088512,6,4,0,9,8,10,1,0,7872297015836928,6,8,3,1,4,12,0,0] [0],.corner [1,72057594037927936,8,0,9,2,8,10,3,1,4,2,0,4,1,1,9,1,0,0] [0],.land 369 531 1 0],[0,1,2,-9,-3887351553943091,-7,-9394114667655468]⟩
def localLedger : Ledger := fun key => if key = (369,531,1,0) then some [(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-9394114667655468,-8610882487532389),(1359848396685639,2719696793371278),(-3887351553943091,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P369L531S1O0
namespace FifthStrict.CloudRoute.Crop.P369L531S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [6,49990624122556928,5,0,2,3,1,4,0,6314519149376000,5,0,7,8,1,4,0,2386490428309248,5,0,2,8,1,4,0,4539182232760320,5,0,9,8,1,4,0,954481089088512,6,4,0,9,8,10,1,0,7872297015836928,6,8,3,1,4,12,0,0] [0],.land 369 531 2 0,.corner [1,72057594037927936,8,0,8,2,3,1,11,4,12,2,0,4,1,1,8,1,0,0] [0]],[0,1,2,-9,-167030944131797,-7,-9096646507948094]⟩
def localLedger : Ledger := fun key => if key = (369,531,2,0) then some [(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9096646507948094,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-167030944131797)] else (none)
end FifthStrict.CloudRoute.Crop.P369L531S2O0
namespace FifthStrict.CloudRoute.Crop.P369L531S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [6,49990624122556928,5,0,2,3,1,4,0,6314519149376000,5,0,7,8,1,4,0,2386490428309248,5,0,2,8,1,4,0,4539182232760320,5,0,9,8,1,4,0,954481089088512,6,4,0,9,8,10,1,0,7872297015836928,6,8,3,1,4,12,0,0] [0],.land 369 531 3 0],[0,1,-7,-9099990700887394]⟩
def localLedger : Ledger := fun key => if key = (369,531,3,0) then some [(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-9099990700887394,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P369L531S3O0
namespace FifthStrict.CloudRoute.Crop.P369L531S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [6,49990624122556928,5,0,2,3,1,4,0,6314519149376000,5,0,7,8,1,4,0,2386490428309248,5,0,2,8,1,4,0,4539182232760320,5,0,9,8,1,4,0,954481089088512,6,4,0,9,8,10,1,0,7872297015836928,6,8,3,1,4,12,0,0] [0],.land 369 531 4 0],[0,1,-7,-9391327479918081]⟩
def localLedger : Ledger := fun key => if key = (369,531,4,0) then some [(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9391327479918081,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P369L531S4O0
namespace FifthStrict.CloudRoute.Crop.P369L531S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [6,49990624122556928,5,0,2,3,1,4,0,6314519149376000,5,0,7,8,1,4,0,2386490428309248,5,0,2,8,1,4,0,4539182232760320,5,0,9,8,1,4,0,954481089088512,6,4,0,9,8,10,1,0,7872297015836928,6,8,3,1,4,12,0,0] [0],.land 369 531 5 0,.corner [1,72057594037927936,9,0,7,2,8,3,1,11,4,12,2,0,4,1,1,7,1,0,2,1,4,1,1,11,1,0,0] [0]],[0,1,2,-9,-47878668358501,-7,-9394114667655468]⟩
def localLedger : Ledger := fun key => if key = (369,531,5,0) then some [(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-9394114667655468,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-47878668358501)] else (none)
end FifthStrict.CloudRoute.Crop.P369L531S5O0
namespace FifthStrict.CloudRoute.Crop.P369L532S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,3,1,4,12,2,1,5,1,1,8,1,0,0] [0],.land 369 532 7 0],[0,1,-7,-10730455895582099]⟩
def localLedger : Ledger := fun key => if key = (369,532,7,0) then some [(60131020892241743,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10730455895582099,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P369L532S7O0
namespace FifthStrict.CloudRoute.Crop.P369L532S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,3,1,4,12,2,1,5,1,1,8,1,0,0] [0],.land 369 532 10 0],[0,1,-7,-10222591090499021]⟩
def localLedger : Ledger := fun key => if key = (369,532,10,0) then some [(60131020892241743,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10222591090499021,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P369L532S10O0
namespace FifthStrict.CloudRoute.Crop.P369L536S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,8,3,4,0] [0],.corner [1,72057594037927936,7,0,9,2,8,10,3,4,2,0,4,1,1,9,1,0,0] [0],.land 369 536 0 0,.corner [1,72057594037927936,4,0,2,3,4,0] [0]],[0,1,2,-9,-3858689925338565,-7,-9122979235113314,3,-5,-5454160349488749]⟩
def localLedger : Ledger := fun key => if key = (369,536,0,0) then some [(60131020892241743,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5454160349488749),(8159090380113834,9518938776799473),(-9122979235113314,-8610882487532389),(1359848396685639,2719696793371278),(-3858689925338565,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P369L536S0O0
namespace FifthStrict.CloudRoute.Crop.P369L536S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,8,3,4,0] [0],.land 369 536 1 0],[0,0,1,-9,-4107368608698798,-7,-10560242167521646]⟩
def localLedger : Ledger := fun key => if key = (369,536,1,0) then some [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10560242167521646,-8610882487532389),(0,2719696793371278),(-4107368608698798,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P369L536S1O0
namespace FifthStrict.CloudRoute.Crop.P369L557S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(1768559438007110,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 557 7 0,.corner [1,72057594037927936,5,0,8,1,6,12,0] [0],.corner [1,72057594037927936,5,0,2,1,6,12,0] [0]],[0,1,-9,-1091212101648705,2,-7,-9097575330335241]⟩
def localLedger : Ledger := fun key => if key = (369,557,7,0) then some [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(1768559438007110,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-9097575330335241),(1359848396685639,2719696793371278),(-2152720621883098,-1091212101648705)] else (none)
end FifthStrict.CloudRoute.Crop.P369L557S7O0
namespace FifthStrict.CloudRoute.Crop.P369L627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 369 627 1 0,.corner [1,72057594037927936,6,0,2,1,11,6,12,0] [0]],[0,1,-9,-126784616133793]⟩
def localLedger : Ledger := fun key => if key = (369,627,1,0) then some [(62489100142917890,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-126784616133793)] else (none)
end FifthStrict.CloudRoute.Crop.P369L627S1O0
namespace FifthStrict.CloudRoute.Crop.P369L627S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(62489100142917890,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 369 627 2 0,.corner [1,72057594037927936,6,0,2,1,11,6,12,0] [0]],[0,1,-9,-259583159065993]⟩
def localLedger : Ledger := fun key => if key = (369,627,2,0) then some [(62489100142917890,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-259583159065993)] else (none)
end FifthStrict.CloudRoute.Crop.P369L627S2O0
namespace FifthStrict.CloudRoute.Crop.P369L651S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61899580330248853,62489100142917890),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 651 0 0,.corner [1,72057594037927936,7,0,2,8,1,11,6,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,-1300268475775303]⟩
def localLedger : Ledger := fun key => if key = (369,651,0,0) then some [(61899580330248853,62489100142917890),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1300268475775303)] else (none)
end FifthStrict.CloudRoute.Crop.P369L651S0O0
namespace FifthStrict.CloudRoute.Crop.P369L651S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,61899580330248853),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 651 1 0,.corner [1,72057594037927936,7,0,2,8,1,11,6,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,8,1,6,12,0] [0]],[0,1,-9,-1242989894274554,2,-6,6742075991918132]⟩
def localLedger : Ledger := fun key => if key = (369,651,1,0) then some [(61310060517579817,61899580330248853),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6742075991918132),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1242989894274554)] else (none)
end FifthStrict.CloudRoute.Crop.P369L651S1O0
namespace FifthStrict.CloudRoute.Crop.P369L651S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,62489100142917890),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 651 4 0,.corner [1,72057594037927936,5,0,2,1,6,12,0] [0]],[0,1,-9,-1108449719294458]⟩
def localLedger : Ledger := fun key => if key = (369,651,4,0) then some [(61310060517579817,62489100142917890),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1108449719294458)] else (none)
end FifthStrict.CloudRoute.Crop.P369L651S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0369Block0003 : List (Ledger × CropRoute.Packet × Box) := [(P369L531S0O0.localLedger,P369L531S0O0.packet,P369L531S0O0.box),(P369L531S1O0.localLedger,P369L531S1O0.packet,P369L531S1O0.box),(P369L531S2O0.localLedger,P369L531S2O0.packet,P369L531S2O0.box),(P369L531S3O0.localLedger,P369L531S3O0.packet,P369L531S3O0.box),(P369L531S4O0.localLedger,P369L531S4O0.packet,P369L531S4O0.box),(P369L531S5O0.localLedger,P369L531S5O0.packet,P369L531S5O0.box),(P369L532S7O0.localLedger,P369L532S7O0.packet,P369L532S7O0.box),(P369L532S10O0.localLedger,P369L532S10O0.packet,P369L532S10O0.box),(P369L536S0O0.localLedger,P369L536S0O0.packet,P369L536S0O0.box),(P369L536S1O0.localLedger,P369L536S1O0.packet,P369L536S1O0.box),(P369L557S7O0.localLedger,P369L557S7O0.packet,P369L557S7O0.box),(P369L627S1O0.localLedger,P369L627S1O0.packet,P369L627S1O0.box),(P369L627S2O0.localLedger,P369L627S2O0.packet,P369L627S2O0.box),(P369L651S0O0.localLedger,P369L651S0O0.packet,P369L651S0O0.box),(P369L651S1O0.localLedger,P369L651S1O0.packet,P369L651S1O0.box),(P369L651S4O0.localLedger,P369L651S4O0.packet,P369L651S4O0.box)]
private theorem batchOK_Part0369Block0003 : CropRoute.batchPackets batchRows_Part0369Block0003 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P369L531S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L531S0O0
namespace FifthStrict.CloudRoute.Crop.P369L531S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L531S1O0
namespace FifthStrict.CloudRoute.Crop.P369L531S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L531S2O0
namespace FifthStrict.CloudRoute.Crop.P369L531S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L531S3O0
namespace FifthStrict.CloudRoute.Crop.P369L531S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L531S4O0
namespace FifthStrict.CloudRoute.Crop.P369L531S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L531S5O0
namespace FifthStrict.CloudRoute.Crop.P369L532S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L532S7O0
namespace FifthStrict.CloudRoute.Crop.P369L532S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L532S10O0
namespace FifthStrict.CloudRoute.Crop.P369L536S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L536S0O0
namespace FifthStrict.CloudRoute.Crop.P369L536S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L536S1O0
namespace FifthStrict.CloudRoute.Crop.P369L557S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L557S7O0
namespace FifthStrict.CloudRoute.Crop.P369L627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L627S1O0
namespace FifthStrict.CloudRoute.Crop.P369L627S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L627S2O0
namespace FifthStrict.CloudRoute.Crop.P369L651S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L651S0O0
namespace FifthStrict.CloudRoute.Crop.P369L651S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L651S1O0
namespace FifthStrict.CloudRoute.Crop.P369L651S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0369Block0003 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0369Block0003 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L651S4O0
