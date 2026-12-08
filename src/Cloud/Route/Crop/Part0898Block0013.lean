import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P898L2703S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,2,1,3,10,0] [0],.corner [1,72057594037927936,7,11,0,6,2,1,3,10,1,4,0] [0],.corner [1,72057594037927936,7,11,0,6,2,1,8,10,1,4,0] [0],.corner [1,72057594037927936,6,11,6,2,1,8,10,1,3,0] [0]],[0,0,0,1,2,-7,-6458161865649292,-8,-6119317785085377,-8,-6799241983428197,-8,-8159090380113836,3,-2,364323244229464673]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P898L2703S1O0
namespace FifthStrict.CloudRoute.Crop.P898L2703S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 898 2703 2 0,.corner [1,72057594037927936,6,11,6,2,1,8,10,1,3,0] [0]],[0,1,-7,-5500074727833776]⟩
def localLedger : Ledger := fun key => if key = (898,2703,2,0) then some [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-5500074727833776),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2703S2O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 898 2708 2 0,.corner [1,72057594037927936,7,0,2,12,1,8,5,4,1,4,0] [0]],[0,1,-7,-400491784207161]⟩
def localLedger : Ledger := fun key => if key = (898,2708,2,0) then some [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-400491784207161),(-5439393586742557,0),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2708S2O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 898 2708 3 0,.corner [1,72057594037927936,7,0,6,2,12,1,8,5,1,5,0] [0]],[0,1,-7,-462739457392765]⟩
def localLedger : Ledger := fun key => if key = (898,2708,3,0) then some [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-462739457392765),(-5439393586742557,0),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2708S3O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 898 2708 4 0,.corner [1,72057594037927936,7,0,2,12,1,8,5,10,1,4,0] [0]],[0,1,-7,-126532414554661]⟩
def localLedger : Ledger := fun key => if key = (898,2708,4,0) then some [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-126532414554661),(-5439393586742557,0),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2708S4O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 898 2708 6 0,.corner [1,72057594037927936,8,0,6,2,12,1,8,10,4,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-5604432138399205]⟩
def localLedger : Ledger := fun key => if key = (898,2708,6,0) then some [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-5604432138399205),(-5439393586742557,0),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2708S6O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(1076360310941548,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 898 2708 7 0,.corner [1,72057594037927936,8,0,6,2,12,1,8,10,4,2,0,4,1,1,6,1,0,0] [0]],[0,1,-7,-4603919650941980]⟩
def localLedger : Ledger := fun key => if key = (898,2708,7,0) then some [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4603919650941980),(-5439393586742557,0),(1076360310941548,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2708S7O0
namespace FifthStrict.CloudRoute.Crop.P898L2864S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,12,1,4,10,2,0,4,1,1,6,1,0,0] [0],.land 898 2864 0 0],[0,1,-7,-7638424183161950]⟩
def localLedger : Ledger := fun key => if key = (898,2864,0,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-13598483966856393,-10878787173485114),(-7638424183161950,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2864S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2864S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2864 5 0,.corner [1,72057594037927936,5,0,2,1,8,4,0] [0]],[0,1,-7,-1255040806301458]⟩
def localLedger : Ledger := fun key => if key = (898,2864,5,0) then some [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1255040806301458),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2864S5O0
namespace FifthStrict.CloudRoute.Crop.P898L2864S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2864 6 0,.corner [1,72057594037927936,5,0,2,1,8,4,0] [0]],[0,1,-7,-4380837266135899]⟩
def localLedger : Ledger := fun key => if key = (898,2864,6,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4380837266135899),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2864S6O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,1,4,10,2,0,3,1,1,6,1,0,0] [0],.land 898 2867 0 0],[0,1,-7,-7075089442188475]⟩
def localLedger : Ledger := fun key => if key = (898,2867,0,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-7075089442188475,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2867S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,1,4,10,2,0,3,1,1,6,1,0,0] [0],.land 898 2867 1 0],[0,1,-7,-7458233360631005]⟩
def localLedger : Ledger := fun key => if key = (898,2867,1,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-7458233360631005,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2867S1O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,2,7,1,4,10,11,2,1,5,1,1,2,1,0,0] [0],.land 898 2867 3 0],[0,1,-7,-8304366776317613]⟩
def localLedger : Ledger := fun key => if key = (898,2867,3,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8304366776317613,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2867S3O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2867 4 0,.corner [1,72057594037927936,8,0,2,12,1,8,5,10,11,2,1,4,1,1,12,1,0,2,2,5,1,1,11,1,0,0] [0]],[0,1,-7,-270107170675232]⟩
def localLedger : Ledger := fun key => if key = (898,2867,4,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-270107170675232),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2867S4O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2867 5 0,.corner [1,72057594037927936,8,0,2,12,1,8,5,10,11,2,1,5,1,1,12,1,0,0] [0]],[0,1,-7,-719928863184818]⟩
def localLedger : Ledger := fun key => if key = (898,2867,5,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-719928863184818),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2867S5O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 898 2867 6 0,.corner [1,72057594037927936,8,0,2,12,1,8,5,10,11,2,1,4,1,1,12,1,0,2,2,5,1,1,11,1,0,0] [0]],[0,1,-7,-60485144435436]⟩
def localLedger : Ledger := fun key => if key = (898,2867,6,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-60485144435436),(-5439393586742557,0),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P898L2867S6O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0898Block0013 : List (Ledger × CropRoute.Packet × Box) := [(P898L2703S1O0.localLedger,P898L2703S1O0.packet,P898L2703S1O0.box),(P898L2703S2O0.localLedger,P898L2703S2O0.packet,P898L2703S2O0.box),(P898L2708S2O0.localLedger,P898L2708S2O0.packet,P898L2708S2O0.box),(P898L2708S3O0.localLedger,P898L2708S3O0.packet,P898L2708S3O0.box),(P898L2708S4O0.localLedger,P898L2708S4O0.packet,P898L2708S4O0.box),(P898L2708S6O0.localLedger,P898L2708S6O0.packet,P898L2708S6O0.box),(P898L2708S7O0.localLedger,P898L2708S7O0.packet,P898L2708S7O0.box),(P898L2864S0O0.localLedger,P898L2864S0O0.packet,P898L2864S0O0.box),(P898L2864S5O0.localLedger,P898L2864S5O0.packet,P898L2864S5O0.box),(P898L2864S6O0.localLedger,P898L2864S6O0.packet,P898L2864S6O0.box),(P898L2867S0O0.localLedger,P898L2867S0O0.packet,P898L2867S0O0.box),(P898L2867S1O0.localLedger,P898L2867S1O0.packet,P898L2867S1O0.box),(P898L2867S3O0.localLedger,P898L2867S3O0.packet,P898L2867S3O0.box),(P898L2867S4O0.localLedger,P898L2867S4O0.packet,P898L2867S4O0.box),(P898L2867S5O0.localLedger,P898L2867S5O0.packet,P898L2867S5O0.box),(P898L2867S6O0.localLedger,P898L2867S6O0.packet,P898L2867S6O0.box)]
private theorem batchOK_Part0898Block0013 : CropRoute.batchPackets batchRows_Part0898Block0013 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P898L2703S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2703S1O0
namespace FifthStrict.CloudRoute.Crop.P898L2703S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2703S2O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2708S2O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2708S3O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2708S4O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2708S6O0
namespace FifthStrict.CloudRoute.Crop.P898L2708S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2708S7O0
namespace FifthStrict.CloudRoute.Crop.P898L2864S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2864S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2864S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2864S5O0
namespace FifthStrict.CloudRoute.Crop.P898L2864S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2864S6O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2867S0O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2867S1O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2867S3O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2867S4O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2867S5O0
namespace FifthStrict.CloudRoute.Crop.P898L2867S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0898Block0013 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0898Block0013 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P898L2867S6O0
