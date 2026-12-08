import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P337L30S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,11,1,6,2,0,2,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,8,10,1,6,0] [0],.land 337 30 0 0],[0,1,2,-9,-7116400781426360,-5,-8587855042205688]⟩
def localLedger : Ledger := fun key => if key = (337,30,0,0) then some [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587855042205688,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-7116400781426360,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L30S0O0
namespace FifthStrict.CloudRoute.Crop.P337L30S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8610882487532389,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,10,1,6,1,5,0] [0],.land 337 30 1 0],[0,1,-5,-8587731103143943]⟩
def localLedger : Ledger := fun key => if key = (337,30,1,0) then some [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587731103143943,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L30S1O0
namespace FifthStrict.CloudRoute.Crop.P337L30S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,7,8,2,10,3,1,6,2,3,8,1,1,2,1,2,1,5,1,1,10,1,0,0,0] [0],.land 337 30 6 0],[0,1,-5,-8133221343566249]⟩
def localLedger : Ledger := fun key => if key = (337,30,6,0) then some [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L30S6O0
namespace FifthStrict.CloudRoute.Crop.P337L33S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,0),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 337 33 0 0,.corner [1,72057594037927936,7,0,7,8,10,1,3,4,1,5,0] [0]],[0,1,-5,-912196538476519]⟩
def localLedger : Ledger := fun key => if key = (337,33,0,0) then some [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-912196538476519),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L33S0O0
namespace FifthStrict.CloudRoute.Crop.P337L33S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 337 33 2 0,.corner [1,72057594037927936,8,0,9,8,10,1,11,3,4,2,2,6,1,1,10,1,0,0] [0]],[0,1,-5,-820558734410665]⟩
def localLedger : Ledger := fun key => if key = (337,33,2,0) then some [(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-820558734410665),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L33S2O0
namespace FifthStrict.CloudRoute.Crop.P337L33S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,6,0] [0],.land 337 33 3 0],[0,1,-5,-8355127027861690]⟩
def localLedger : Ledger := fun key => if key = (337,33,3,0) then some [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(5439393586742556,10878787173485113),(-8355127027861690,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L33S3O0
namespace FifthStrict.CloudRoute.Crop.P337L33S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,11,6,2,0,3,1,1,9,1,0,0] [0],.land 337 33 4 0],[0,1,-5,-8355124145557929]⟩
def localLedger : Ledger := fun key => if key = (337,33,4,0) then some [(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8355124145557929,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L33S4O0
namespace FifthStrict.CloudRoute.Crop.P337L35S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,10,1,6,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,6,0] [0],.land 337 35 0 0],[0,1,2,-5,-5255617898908226,-4,3860842285672476]⟩
def localLedger : Ledger := fun key => if key = (337,35,0,0) then some [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(3860842285672476,5439393586742556),(-5255617898908226,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S0O0
namespace FifthStrict.CloudRoute.Crop.P337L35S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,10,1,6,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,4,0,2,1,6,0] [0],.land 337 35 1 0],[0,1,2,-5,-5199240037332951,-4,3967178397770187]⟩
def localLedger : Ledger := fun key => if key = (337,35,1,0) then some [(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(0,7074237752028440),(3967178397770187,5439393586742556),(-5199240037332951,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S1O0
namespace FifthStrict.CloudRoute.Crop.P337L35S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,10,1,6,12,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,0,2,10,1,6,12,2,0,3,1,1,2,1,0,0] [0],.land 337 35 2 0],[0,1,2,-5,-5473228950599007,-4,3515927082594888]⟩
def localLedger : Ledger := fun key => if key = (337,35,2,0) then some [(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(3515927082594888,5439393586742556),(-5473228950599007,-4305441243766195),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S2O0
namespace FifthStrict.CloudRoute.Crop.P337L35S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,6,0] [0],.corner [1,72057594037927936,7,0,2,8,10,11,1,6,0] [0],.land 337 35 3 0],[0,1,2,-9,-3172771525963707,-5,-6730631804833028]⟩
def localLedger : Ledger := fun key => if key = (337,35,3,0) then some [(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-6730631804833028,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-3172771525963707,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S3O0
namespace FifthStrict.CloudRoute.Crop.P337L35S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,6,0] [0],.land 337 35 4 0],[0,1,-5,-6196973263388134]⟩
def localLedger : Ledger := fun key => if key = (337,35,4,0) then some [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-6196973263388134,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S4O0
namespace FifthStrict.CloudRoute.Crop.P337L35S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,6,0] [0],.corner [1,72057594037927936,8,0,2,8,10,11,1,3,6,2,3,7,1,1,11,1,0,0] [0],.land 337 35 5 0],[0,1,2,-9,-2573319357130602,-5,-6197001365849808]⟩
def localLedger : Ledger := fun key => if key = (337,35,5,0) then some [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-6197001365849808,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2573319357130602,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S5O0
namespace FifthStrict.CloudRoute.Crop.P337L35S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,6,0] [0],.land 337 35 6 0],[0,1,-5,-6164522846489093]⟩
def localLedger : Ledger := fun key => if key = (337,35,6,0) then some [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-6164522846489093,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S6O0
namespace FifthStrict.CloudRoute.Crop.P337L35S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,10,1,6,0] [0],.corner [1,72057594037927936,8,0,9,2,10,11,1,3,6,2,0,4,1,1,9,1,0,0] [0],.land 337 35 7 0],[0,1,2,-9,-4168441743101584,-5,-6164558154710172]⟩
def localLedger : Ledger := fun key => if key = (337,35,7,0) then some [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-6164558154710172,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4168441743101584,0)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S7O0
namespace FifthStrict.CloudRoute.Crop.P337L35S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,1,11,6,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,8,10,1,3,6,0] [0],.land 337 35 8 0,.corner [1,72057594037927936,7,0,9,2,8,1,11,6,1,6,0] [0]],[0,1,2,3,-9,-341765565642190,-9,-3957075923086071,-5,-6196973263388134]⟩
def localLedger : Ledger := fun key => if key = (337,35,8,0) then some [(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-6196973263388134,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-3957075923086071,-341765565642190)] else (none)
end FifthStrict.CloudRoute.Crop.P337L35S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0337Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P337L30S0O0.localLedger,P337L30S0O0.packet,P337L30S0O0.box),(P337L30S1O0.localLedger,P337L30S1O0.packet,P337L30S1O0.box),(P337L30S6O0.localLedger,P337L30S6O0.packet,P337L30S6O0.box),(P337L33S0O0.localLedger,P337L33S0O0.packet,P337L33S0O0.box),(P337L33S2O0.localLedger,P337L33S2O0.packet,P337L33S2O0.box),(P337L33S3O0.localLedger,P337L33S3O0.packet,P337L33S3O0.box),(P337L33S4O0.localLedger,P337L33S4O0.packet,P337L33S4O0.box),(P337L35S0O0.localLedger,P337L35S0O0.packet,P337L35S0O0.box),(P337L35S1O0.localLedger,P337L35S1O0.packet,P337L35S1O0.box),(P337L35S2O0.localLedger,P337L35S2O0.packet,P337L35S2O0.box),(P337L35S3O0.localLedger,P337L35S3O0.packet,P337L35S3O0.box),(P337L35S4O0.localLedger,P337L35S4O0.packet,P337L35S4O0.box),(P337L35S5O0.localLedger,P337L35S5O0.packet,P337L35S5O0.box),(P337L35S6O0.localLedger,P337L35S6O0.packet,P337L35S6O0.box),(P337L35S7O0.localLedger,P337L35S7O0.packet,P337L35S7O0.box),(P337L35S8O0.localLedger,P337L35S8O0.packet,P337L35S8O0.box)]
private theorem batchOK_Part0337Block0000 : CropRoute.batchPackets batchRows_Part0337Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P337L30S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L30S0O0
namespace FifthStrict.CloudRoute.Crop.P337L30S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L30S1O0
namespace FifthStrict.CloudRoute.Crop.P337L30S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L30S6O0
namespace FifthStrict.CloudRoute.Crop.P337L33S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L33S0O0
namespace FifthStrict.CloudRoute.Crop.P337L33S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L33S2O0
namespace FifthStrict.CloudRoute.Crop.P337L33S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L33S3O0
namespace FifthStrict.CloudRoute.Crop.P337L33S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L33S4O0
namespace FifthStrict.CloudRoute.Crop.P337L35S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S0O0
namespace FifthStrict.CloudRoute.Crop.P337L35S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S1O0
namespace FifthStrict.CloudRoute.Crop.P337L35S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S2O0
namespace FifthStrict.CloudRoute.Crop.P337L35S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S3O0
namespace FifthStrict.CloudRoute.Crop.P337L35S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S4O0
namespace FifthStrict.CloudRoute.Crop.P337L35S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S5O0
namespace FifthStrict.CloudRoute.Crop.P337L35S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S6O0
namespace FifthStrict.CloudRoute.Crop.P337L35S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S7O0
namespace FifthStrict.CloudRoute.Crop.P337L35S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0337Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0337Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P337L35S8O0
