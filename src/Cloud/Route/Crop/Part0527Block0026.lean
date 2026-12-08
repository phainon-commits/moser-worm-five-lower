import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2385S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,7,1,4,5,0] [0],.corner [5,12439593960157440,7,7,10,1,11,5,12,0,2,0,3,1,1,10,1,0,0,2810937406082048,6,8,5,0,7,10,1,2,0,3,1,1,5,1,0,0,20130184775652608,7,7,10,1,11,5,12,9,2,0,3,1,1,10,1,0,0,19495941349020672,6,7,10,1,11,5,0,2,0,3,1,1,10,1,0,0,17180936547015168,6,1,5,12,0,7,10,2,1,4,1,1,12,1,0,0] [0],.land 527 2385 13 0,.corner [1,72057594037927936,7,9,0,7,10,1,4,5,2,2,5,1,1,10,1,0,0] [0]],[0,1,2,-9,2165241349423127,-7,14237384425833530,3,-5,12683912770368352]⟩
def localLedger : Ledger := fun key => if key = (527,2385,13,0) then some [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12683912770368352),(-16318180760227671,-14958332363542032),(14237384425833530,15069044353181679),(-5439393586742557,-4079545190056918),(2165241349423127,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2385S13O0
namespace FifthStrict.CloudRoute.Crop.P527L2385S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,0,7,1,4,0] [0],.land 527 2385 15 0],[0,1,-7,13191407199418074]⟩
def localLedger : Ledger := fun key => if key = (527,2385,15,0) then some [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(13191407199418074,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2385S15O0
namespace FifthStrict.CloudRoute.Crop.P527L2385S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,0,7,10,1,4,5,2,2,3,6,1,1,1,1,0,2,0,4,1,1,2,1,0,0] [0],.land 527 2385 25 0],[0,1,-7,13290870458196447]⟩
def localLedger : Ledger := fun key => if key = (527,2385,25,0) then some [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-13598483966856393,-12238635570170754),(13290870458196447,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2385S25O0
namespace FifthStrict.CloudRoute.Crop.P527L2423S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(312150740808254927,313035020527258482),(0,3537118876014220),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,7,10,1,4,5,2,0,3,1,1,2,1,0,0] [0],.land 527 2423 0 0],[0,1,-9,2875538994588836]⟩
def localLedger : Ledger := fun key => if key = (527,2423,0,0) then some [(4716158501352293,5895198126690366),(312150740808254927,313035020527258482),(0,3537118876014220),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2875538994588836,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2423S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2423S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2423 2 0,.corner [1,72057594037927936,9,9,0,2,7,1,11,4,5,12,2,3,8,1,1,1,1,2,2,5,1,1,4,1,0,0,0] [0]],[0,1,-9,4242301497566401]⟩
def localLedger : Ledger := fun key => if key = (527,2423,2,0) then some [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4242301497566401)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2423S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2423S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2423 3 0,.corner [1,72057594037927936,6,0,2,7,1,11,5,0] [0],.corner [1,72057594037927936,6,0,2,7,1,11,4,0] [0]],[0,1,-9,3076951499139892,1,-7,12840027709579344,2,-5,10024303723801391]⟩
def localLedger : Ledger := fun key => if key = (527,2423,3,0) then some [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10024303723801391),(-12238635570170754,-11558711371827934),(12378143575827807,12840027709579344),(-4079545190056918,-2719696793371279),(2152720621883097,3076951499139892)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2423S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2427S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2427 1 0,.corner [1,72057594037927936,9,9,0,2,7,1,11,4,5,12,2,3,8,1,1,1,1,2,2,5,1,1,4,1,0,0,0] [0]],[0,1,-9,4230137455116858]⟩
def localLedger : Ledger := fun key => if key = (527,2427,1,0) then some [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4230137455116858)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2427S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2427S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2427 2 0,.corner [1,72057594037927936,7,0,2,7,1,11,4,5,2,0,3,1,1,2,1,0,0] [0]],[0,1,-9,3572799259265264]⟩
def localLedger : Ledger := fun key => if key = (527,2427,2,0) then some [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3572799259265264)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2427S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2427S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2427 3 0,.corner [1,72057594037927936,5,0,7,1,11,4,0] [0],.corner [1,72057594037927936,7,0,9,7,1,11,4,5,2,3,6,1,1,11,1,0,0] [0]],[0,1,-9,3474284278424430,2,-5,10570903809135498]⟩
def localLedger : Ledger := fun key => if key = (527,2427,3,0) then some [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9687242798473936,10570903809135498),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3474284278424430)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2427S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2428S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(312150740808254927,313035020527258482),(0,3537118876014220),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,7,10,1,4,0] [0],.land 527 2428 0 0],[0,1,-9,2438593273557887]⟩
def localLedger : Ledger := fun key => if key = (527,2428,0,0) then some [(4716158501352293,5895198126690366),(312150740808254927,313035020527258482),(0,3537118876014220),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2438593273557887,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2428S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2428S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2428 4 0,.corner [1,72057594037927936,7,0,2,7,1,11,5,4,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,7,1,11,4,0] [0]],[0,1,-9,3186107945468247,2,-5,10051466554449929]⟩
def localLedger : Ledger := fun key => if key = (527,2428,4,0) then some [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10051466554449929),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3186107945468247)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2428S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2439S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 2439 5 0,.corner [1,72057594037927936,6,9,10,1,4,5,0,2,2,5,1,1,4,1,0,0] [0]],[0,1,-5,12882324796703667]⟩
def localLedger : Ledger := fun key => if key = (527,2439,5,0) then some [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12882324796703667),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2439S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2442S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2442 2 0,.corner [3,35287757793570048,6,0,7,1,11,8,5,0,20712995566601984,6,8,5,0,7,10,1,0,16056840677755904,6,8,5,12,9,7,1,0] [0]],[0,1,-7,16010793872700975]⟩
def localLedger : Ledger := fun key => if key = (527,2442,2,0) then some [(0,2358079250676146),(311266461089251372,313035020527258482),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(15069044353181679,16010793872700975),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2442S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2445S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2445 1 0,.corner [1,72057594037927936,4,0,1,8,5,0] [0]],[0,1,-7,16798109556678184]⟩
def localLedger : Ledger := fun key => if key = (527,2445,1,0) then some [(0,4716158501352293),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,16798109556678184),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2445S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2445S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2445 2 0,.corner [1,72057594037927936,4,0,1,8,5,0] [0]],[0,1,-7,16798108115526303]⟩
def localLedger : Ledger := fun key => if key = (527,2445,2,0) then some [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16798108115526303),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2445S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2445S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,17221764975064777),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2445 3 0,.corner [1,72057594037927936,5,0,2,1,11,5,0] [0],.corner [1,72057594037927936,4,0,1,8,5,0] [0]],[0,1,-9,4068871839084035,2,-7,16798093704007495]⟩
def localLedger : Ledger := fun key => if key = (527,2445,3,0) then some [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(16145404664123228,16798093704007495),(-4079545190056918,-2719696793371279),(2152720621883097,4068871839084035)] else (none)
end FifthStrict.CloudRoute.Crop.P527L2445S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0527Block0026 : List (Ledger × CropRoute.Packet × Box) := [(P527L2385S13O0.localLedger,P527L2385S13O0.packet,P527L2385S13O0.box),(P527L2385S15O0.localLedger,P527L2385S15O0.packet,P527L2385S15O0.box),(P527L2385S25O0.localLedger,P527L2385S25O0.packet,P527L2385S25O0.box),(P527L2423S0O0.localLedger,P527L2423S0O0.packet,P527L2423S0O0.box),(P527L2423S2O0.localLedger,P527L2423S2O0.packet,P527L2423S2O0.box),(P527L2423S3O0.localLedger,P527L2423S3O0.packet,P527L2423S3O0.box),(P527L2427S1O0.localLedger,P527L2427S1O0.packet,P527L2427S1O0.box),(P527L2427S2O0.localLedger,P527L2427S2O0.packet,P527L2427S2O0.box),(P527L2427S3O0.localLedger,P527L2427S3O0.packet,P527L2427S3O0.box),(P527L2428S0O0.localLedger,P527L2428S0O0.packet,P527L2428S0O0.box),(P527L2428S4O0.localLedger,P527L2428S4O0.packet,P527L2428S4O0.box),(P527L2439S5O0.localLedger,P527L2439S5O0.packet,P527L2439S5O0.box),(P527L2442S2O0.localLedger,P527L2442S2O0.packet,P527L2442S2O0.box),(P527L2445S1O0.localLedger,P527L2445S1O0.packet,P527L2445S1O0.box),(P527L2445S2O0.localLedger,P527L2445S2O0.packet,P527L2445S2O0.box),(P527L2445S3O0.localLedger,P527L2445S3O0.packet,P527L2445S3O0.box)]
private theorem batchOK_Part0527Block0026 : CropRoute.batchPackets batchRows_Part0527Block0026 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P527L2385S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2385S13O0
namespace FifthStrict.CloudRoute.Crop.P527L2385S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2385S15O0
namespace FifthStrict.CloudRoute.Crop.P527L2385S25O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2385S25O0
namespace FifthStrict.CloudRoute.Crop.P527L2423S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2423S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2423S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2423S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2423S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2423S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2427S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2427S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2427S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2427S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2427S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2427S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2428S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2428S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2428S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2428S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2439S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2439S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2442S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2442S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2445S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2445S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2445S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2445S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2445S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0527Block0026 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0527Block0026 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P527L2445S3O0
