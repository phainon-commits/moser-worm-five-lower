import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P302L893S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 893 1 0],[0,1,-9,3013287894231441]⟩
def localLedger : Ledger := fun key => if key = (302,893,1,0) then some [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(3013287894231441,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L893S1O0
namespace FifthStrict.CloudRoute.Crop.P302L894S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 894 0 0],[0,1,-9,2524601938377498]⟩
def localLedger : Ledger := fun key => if key = (302,894,0,0) then some [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2524601938377498,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L894S0O0
namespace FifthStrict.CloudRoute.Crop.P302L902S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 902 2 0],[0,1,-9,3426381110483955,0,-5,10622862378468426]⟩
def localLedger : Ledger := fun key => if key = (302,902,2,0) then some [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10622862378468426),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(3426381110483955,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L902S2O0
namespace FifthStrict.CloudRoute.Crop.P302L939S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,589519812669036),(124683440379501259,125125580239003036),(5305678314021330,7074237752028440),(-1359848396685640,-679924198342820),(9687242798473936,10763603109415485),(2719696793371278,3399620991714097),(11839963420357033,12109053498092420),(-1359848396685640,0),(2152720621883097,3229080932824645)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,10,1,6,4,12,1,1,0] [0],.corner [1,72057594037927936,8,0,9,2,10,1,6,4,12,1,5,0] [0],.corner [1,72057594037927936,5,0,10,1,6,4,0] [0],.corner [2,48053139735857152,6,6,4,7,0,8,1,0,24004454302070784,6,6,4,7,0,2,1,0] [0]],[0,0,1,2,-5,10225422953944710,1,2,-5,10225422953944710,-2,124904510309252147,3,-7,11974508459224726,-8,-679924198342820,-3,6189958033024885]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P302L939S0O0
namespace FifthStrict.CloudRoute.Crop.P302L981S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,589519812669036),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,4759469388399736),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 302 981 0 0,.corner [1,72057594037927936,4,0,1,6,4,0] [0]],[0,1,-5,10712448702832021]⟩
def localLedger : Ledger := fun key => if key = (302,981,0,0) then some [(0,589519812669036),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9687242798473936,10712448702832021),(4079545190056917,4759469388399736),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L981S0O0
namespace FifthStrict.CloudRoute.Crop.P302L981S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 981 1 0,.corner [2,53038407149096704,5,0,2,1,6,4,0,19019186888831232,5,0,5,1,6,4,0] [0]],[0,1,-9,3698227030903323,0,-8,-255724474905262,2,-6,5438536101373506,0,-5,10297083510639491]⟩
def localLedger : Ledger := fun key => if key = (302,981,1,0) then some [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10297083510639491),(4079545190056917,5438536101373506),(11839963420357033,12916323731298582),(-2719696793371279,-255724474905262),(3698227030903323,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L981S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,10,1,6,4,7,1,4,0] [0],.land 302 1000 0 0],[0,1,-9,174747591877319]⟩
def localLedger : Ledger := fun key => if key = (302,1000,0,0) then some [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(174747591877319,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1000S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,6,4,0,0] [0],.land 302 1000 6 0],[0,1,-9,700693088456393]⟩
def localLedger : Ledger := fun key => if key = (302,1000,6,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(700693088456393,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1000S6O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,6,4,0] [0],.land 302 1000 7 0],[0,1,-9,564405516820878]⟩
def localLedger : Ledger := fun key => if key = (302,1000,7,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(564405516820878,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1000S7O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 1000 8 0],[0,1,-9,419405461490236]⟩
def localLedger : Ledger := fun key => if key = (302,1000,8,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-2719696793371279,0),(419405461490236,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1000S8O0
namespace FifthStrict.CloudRoute.Crop.P302L1004S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,1,6,4,0,0] [0],.land 302 1004 2 0],[0,1,-9,1633013871795826]⟩
def localLedger : Ledger := fun key => if key = (302,1004,2,0) then some [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(1633013871795826,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1004S2O0
namespace FifthStrict.CloudRoute.Crop.P302L1004S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,6,4,0] [0],.land 302 1004 3 0],[0,1,-9,1531758540653730]⟩
def localLedger : Ledger := fun key => if key = (302,1004,3,0) then some [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1531758540653730,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1004S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1004S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 1004 4 0],[0,1,-9,1435824662831334]⟩
def localLedger : Ledger := fun key => if key = (302,1004,4,0) then some [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(1435824662831334,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1004S4O0
namespace FifthStrict.CloudRoute.Crop.P302L1005S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,1,6,4,0] [0],.land 302 1005 3 0],[0,1,-9,1617002674400598]⟩
def localLedger : Ledger := fun key => if key = (302,1005,3,0) then some [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(1617002674400598,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1005S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1005S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 1005 4 0],[0,1,-9,1560402154859746]⟩
def localLedger : Ledger := fun key => if key = (302,1005,4,0) then some [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(1560402154859746,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1005S4O0
namespace FifthStrict.CloudRoute.Crop.P302L1006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,6,4,0] [0],.corner [1,72057594037927936,6,0,9,1,11,6,4,0] [0],.land 302 1006 1 0,.corner [1,72057594037927936,7,0,9,1,11,6,4,7,2,0,3,1,1,9,1,0,0] [0]],[0,1,2,-9,3382172335389806,3,-7,12438854260532584,1,-5,10267288416080748,-5,9239946724635379]⟩
def localLedger : Ledger := fun key => if key = (302,1006,1,0) then some [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(9239946724635379,10267288416080748),(1359848396685639,2719696793371278),(10763603109415485,12438854260532584),(-5439393586742557,-2719696793371279),(3382172335389806,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L1006S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0302Block0005 : List (Ledger × CropRoute.Packet × Box) := [(P302L893S1O0.localLedger,P302L893S1O0.packet,P302L893S1O0.box),(P302L894S0O0.localLedger,P302L894S0O0.packet,P302L894S0O0.box),(P302L902S2O0.localLedger,P302L902S2O0.packet,P302L902S2O0.box),(P302L939S0O0.localLedger,P302L939S0O0.packet,P302L939S0O0.box),(P302L981S0O0.localLedger,P302L981S0O0.packet,P302L981S0O0.box),(P302L981S1O0.localLedger,P302L981S1O0.packet,P302L981S1O0.box),(P302L1000S0O0.localLedger,P302L1000S0O0.packet,P302L1000S0O0.box),(P302L1000S6O0.localLedger,P302L1000S6O0.packet,P302L1000S6O0.box),(P302L1000S7O0.localLedger,P302L1000S7O0.packet,P302L1000S7O0.box),(P302L1000S8O0.localLedger,P302L1000S8O0.packet,P302L1000S8O0.box),(P302L1004S2O0.localLedger,P302L1004S2O0.packet,P302L1004S2O0.box),(P302L1004S3O0.localLedger,P302L1004S3O0.packet,P302L1004S3O0.box),(P302L1004S4O0.localLedger,P302L1004S4O0.packet,P302L1004S4O0.box),(P302L1005S3O0.localLedger,P302L1005S3O0.packet,P302L1005S3O0.box),(P302L1005S4O0.localLedger,P302L1005S4O0.packet,P302L1005S4O0.box),(P302L1006S1O0.localLedger,P302L1006S1O0.packet,P302L1006S1O0.box)]
private theorem batchOK_Part0302Block0005 : CropRoute.batchPackets batchRows_Part0302Block0005 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P302L893S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L893S1O0
namespace FifthStrict.CloudRoute.Crop.P302L894S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L894S0O0
namespace FifthStrict.CloudRoute.Crop.P302L902S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L902S2O0
namespace FifthStrict.CloudRoute.Crop.P302L939S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L939S0O0
namespace FifthStrict.CloudRoute.Crop.P302L981S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L981S0O0
namespace FifthStrict.CloudRoute.Crop.P302L981S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L981S1O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1000S0O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1000S6O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1000S7O0
namespace FifthStrict.CloudRoute.Crop.P302L1000S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1000S8O0
namespace FifthStrict.CloudRoute.Crop.P302L1004S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1004S2O0
namespace FifthStrict.CloudRoute.Crop.P302L1004S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1004S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1004S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1004S4O0
namespace FifthStrict.CloudRoute.Crop.P302L1005S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1005S3O0
namespace FifthStrict.CloudRoute.Crop.P302L1005S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1005S4O0
namespace FifthStrict.CloudRoute.Crop.P302L1006S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0005 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0005 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L1006S1O0
