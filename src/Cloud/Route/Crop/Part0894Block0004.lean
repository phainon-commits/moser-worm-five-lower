import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P894L3461S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3461 13 0,.corner [1,72057594037927936,8,0,9,2,10,3,11,8,4,2,3,6,1,1,3,1,0,2,1,5,1,1,0,1,0,0] [0],.corner [1,72057594037927936,7,0,9,10,1,3,8,4,2,4,6,1,1,8,1,0,2,0,2,1,1,0,1,0,0] [0]],[0,1,-7,16552391719856969,2,-5,12540848182013569]⟩
def localLedger : Ledger := fun key => if key = (894,3461,13,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12540848182013569),(16318180760227669,21757574346970226),(12916323731298582,16552391719856969),(5439393586742556,8159090380113834),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3461S13O0
namespace FifthStrict.CloudRoute.Crop.P894L3462S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52239816416174336,6,4,0,9,2,1,11,0,19817777621753600,5,0,2,3,11,4,0] [0],.land 894 3462 0 0,.corner [1,72057594037927936,5,0,9,1,11,8,0] [0],.corner [1,72057594037927936,7,0,9,1,3,11,8,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-9,185688816956038,2,-7,15569872734206954,3,-5,11964435708298151]⟩
def localLedger : Ledger := fun key => if key = (894,3462,0,0) then some [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,11964435708298151),(13598483966856391,16318180760227669),(12916323731298582,15569872734206954),(5439393586742556,6799241983428195),(185688816956038,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3462S0O0
namespace FifthStrict.CloudRoute.Crop.P894L3462S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 3462 1 0,.corner [1,72057594037927936,8,0,9,2,1,3,11,8,5,2,2,6,1,1,1,1,0,0] [0],.corner [1,72057594037927936,5,0,9,1,11,4,0] [0]],[0,1,-7,15045013145570031,2,-5,11623862695837289]⟩
def localLedger : Ledger := fun key => if key = (894,3462,1,0) then some [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(8610882487532388,11623862695837289),(10878787173485113,13598483966856391),(12916323731298582,15045013145570031),(5439393586742556,6799241983428195),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3462S1O0
namespace FifthStrict.CloudRoute.Crop.P894L3462S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [2,52239816416174336,6,4,0,9,2,1,11,0,19817777621753600,5,0,2,3,11,4,0] [0],.land 894 3462 2 0,.corner [2,52239816416174336,6,4,0,9,2,1,11,0,19817777621753600,5,0,2,3,11,4,0] [9,4,0,0,0],.corner [1,72057594037927936,8,0,9,6,1,3,11,8,4,2,2,6,1,1,1,1,0,0] [0]],[0,1,-9,1322229468710243,2,-7,16091201500736019,3,-5,11593835575825744]⟩
def localLedger : Ledger := fun key => if key = (894,3462,2,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,11593835575825744),(16318180760227669,21757574346970226),(12916323731298582,16091201500736019),(5439393586742556,8159090380113834),(1322229468710243,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L3462S2O0
namespace FifthStrict.CloudRoute.Crop.P894L4184S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(14148475504056880,15917034942063990),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 894 4184 0 0,.corner [1,72057594037927936,8,0,9,2,3,1,11,8,5,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,14131551275742205]⟩
def localLedger : Ledger := fun key => if key = (894,4184,0,0) then some [(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(14148475504056880,15917034942063990),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,14131551275742205),(0,2719696793371278),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P894L4184S0O0
namespace FifthStrict.CloudRoute.Crop.P894L4579S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(382008838609535774,389083076361564214),(14148475504056880,15917034942063990),(19037877553598947,21757574346970226),(10763603109415485,11301783264886259),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,5439393586742556),(2690900777353871,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,6,1,3,4,5,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,1,3,8,5,0] [0],.corner [1,72057594037927936,8,0,9,6,1,3,8,4,5,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,4,0,9,1,4,0] [0],.corner [1,72057594037927936,8,0,9,6,1,3,11,4,5,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,7,0,9,1,3,11,8,5,0] [0],.corner [1,72057594037927936,9,0,9,6,1,3,11,8,4,5,2,0,4,1,1,9,1,0,2,1,4,1,1,8,1,0,0] [0],.corner [1,72057594037927936,5,0,9,1,3,4,0] [0]],[0,1,-7,15069044353181679,2,1,-7,15069044353181679,-1,1179039625338073,3,-3,15032755223060435,4,5,-7,15069044353181679,6,5,-7,15069044353181679,-1,1179039625338073,3,-3,15032755223060435,-8,2719696793371278,7,-2,385545957485549994]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L4579S0O0
namespace FifthStrict.CloudRoute.Crop.P894L4579S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,6,1,3,11,8,4,2,0,4,1,1,9,1,0,0] [0],.land 894 4579 1 0,.corner [1,72057594037927936,6,0,9,6,1,11,8,0] [0],.corner [1,72057594037927936,6,0,9,1,3,11,8,0] [0],.corner [1,72057594037927936,5,0,9,6,1,8,0] [0]],[0,1,2,-8,3955440936277350,3,-7,16020041744319803,-7,13338446484659989,4,-6,14704714672542453]⟩
def localLedger : Ledger := fun key => if key = (894,4579,1,0) then some [(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(10878787173485113,14704714672542453),(13338446484659989,16020041744319803),(0,3955440936277350),(2152720621883097,3229080932824645)] else (none)
end FifthStrict.CloudRoute.Crop.P894L4579S1O0
namespace FifthStrict.CloudRoute.Crop.P894L4579S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(389083076361564214,396157314113592655),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,11839963420357033),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,3,4,0] [0],.corner [1,72057594037927936,6,0,9,6,1,3,8,1,5,0] [0],.corner [1,72057594037927936,4,0,9,1,4,0] [0]],[0,1,2,-3,15917034942063990,-6,13598483966856391,0,-2,392620195237578434]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P894L4579S2O0
namespace FifthStrict.CloudRoute.Crop.P894L4842S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(17685594380071100,19454153818078210),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,1359848396685639),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 894 4842 0 0,.corner [1,72057594037927936,8,0,9,2,1,3,11,8,5,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,16119894114105981]⟩
def localLedger : Ledger := fun key => if key = (894,4842,0,0) then some [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(17685594380071100,19454153818078210),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,16119894114105981),(0,1359848396685639),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P894L4842S0O0
namespace FifthStrict.CloudRoute.Crop.P894L4842S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 894 4842 1 0,.corner [1,72057594037927936,6,0,9,2,1,11,8,0] [6,2,0,9,5,0,4,8,12,10,0,1,0,0,0,0,0,0,0]],[0,1,-7,15010667613947793]⟩
def localLedger : Ledger := fun key => if key = (894,4842,1,0) then some [(4716158501352293,9432317002704587),(389083076361564214,396157314113592655),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(12916323731298582,15010667613947793),(0,2719696793371278),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P894L4842S1O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(367860363105478894,374934600857507334),(17685594380071100,18569874099074655),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 894 5017 0 0,.corner [1,72057594037927936,9,0,9,2,3,1,11,8,4,5,2,0,5,1,1,9,1,2,2,5,1,1,3,1,0,0,0] [0],.corner [1,72057594037927936,5,0,1,3,8,4,0] [0]],[0,1,-7,16707376075417506,2,-5,10830053902061323]⟩
def localLedger : Ledger := fun key => if key = (894,5017,0,0) then some [(0,4716158501352293),(367860363105478894,374934600857507334),(17685594380071100,18569874099074655),(16318180760227669,19037877553598947),(8610882487532388,10830053902061323),(16318180760227669,19037877553598947),(12916323731298582,16707376075417506),(2719696793371278,4079545190056917),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P894L5017S0O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 894 5017 1 0,.corner [1,72057594037927936,5,0,1,3,8,4,0] [0]],[0,1,-5,11276092570883918]⟩
def localLedger : Ledger := fun key => if key = (894,5017,1,0) then some [(0,4716158501352293),(374934600857507334,382008838609535774),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,11276092570883918),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P894L5017S1O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 894 5017 2 0,.corner [1,72057594037927936,5,0,1,11,8,5,0] [0],.corner [1,72057594037927936,5,0,9,1,11,4,0] [0]],[0,1,-7,16727788550656570,2,-5,12375152465099294]⟩
def localLedger : Ledger := fun key => if key = (894,5017,2,0) then some [(0,4716158501352293),(382008838609535774,389083076361564214),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,12375152465099294),(10878787173485113,16318180760227669),(12916323731298582,16727788550656570),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P894L5017S2O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 894 5017 3 0,.corner [1,72057594037927936,9,0,9,6,1,3,7,11,8,4,2,2,7,1,1,1,1,2,0,2,1,1,1,1,0,0,0] [0]],[0,1,-5,11683751923970032]⟩
def localLedger : Ledger := fun key => if key = (894,5017,3,0) then some [(0,4716158501352293),(382008838609535774,389083076361564214),(17685594380071100,21222713256085320),(16318180760227669,19037877553598947),(8610882487532388,11683751923970032),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P894L5017S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0894Block0004 : List (Ledger × CropRoute.Packet × Box) := [(P894L3461S13O0.localLedger,P894L3461S13O0.packet,P894L3461S13O0.box),(P894L3462S0O0.localLedger,P894L3462S0O0.packet,P894L3462S0O0.box),(P894L3462S1O0.localLedger,P894L3462S1O0.packet,P894L3462S1O0.box),(P894L3462S2O0.localLedger,P894L3462S2O0.packet,P894L3462S2O0.box),(P894L4184S0O0.localLedger,P894L4184S0O0.packet,P894L4184S0O0.box),(P894L4579S0O0.localLedger,P894L4579S0O0.packet,P894L4579S0O0.box),(P894L4579S1O0.localLedger,P894L4579S1O0.packet,P894L4579S1O0.box),(P894L4579S2O0.localLedger,P894L4579S2O0.packet,P894L4579S2O0.box),(P894L4842S0O0.localLedger,P894L4842S0O0.packet,P894L4842S0O0.box),(P894L4842S1O0.localLedger,P894L4842S1O0.packet,P894L4842S1O0.box),(P894L5017S0O0.localLedger,P894L5017S0O0.packet,P894L5017S0O0.box),(P894L5017S1O0.localLedger,P894L5017S1O0.packet,P894L5017S1O0.box),(P894L5017S2O0.localLedger,P894L5017S2O0.packet,P894L5017S2O0.box),(P894L5017S3O0.localLedger,P894L5017S3O0.packet,P894L5017S3O0.box)]
private theorem batchOK_Part0894Block0004 : CropRoute.batchPackets batchRows_Part0894Block0004 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P894L3461S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3461S13O0
namespace FifthStrict.CloudRoute.Crop.P894L3462S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3462S0O0
namespace FifthStrict.CloudRoute.Crop.P894L3462S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3462S1O0
namespace FifthStrict.CloudRoute.Crop.P894L3462S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L3462S2O0
namespace FifthStrict.CloudRoute.Crop.P894L4184S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L4184S0O0
namespace FifthStrict.CloudRoute.Crop.P894L4579S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L4579S0O0
namespace FifthStrict.CloudRoute.Crop.P894L4579S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L4579S1O0
namespace FifthStrict.CloudRoute.Crop.P894L4579S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L4579S2O0
namespace FifthStrict.CloudRoute.Crop.P894L4842S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L4842S0O0
namespace FifthStrict.CloudRoute.Crop.P894L4842S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L4842S1O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L5017S0O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L5017S1O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L5017S2O0
namespace FifthStrict.CloudRoute.Crop.P894L5017S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0894Block0004 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0894Block0004 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P894L5017S3O0
