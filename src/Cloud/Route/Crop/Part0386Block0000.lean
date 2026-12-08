import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P386L431S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-24477271140341506,-21757574346970227),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,7,8,1,4,0] [0],.corner [1,72057594037927936,6,7,2,8,12,1,4,2,0,3,1,1,2,1,0,0] [0],.land 386 431 0 0],[0,1,2,-9,1432657010997427,-7,-1447427376623322]⟩
def localLedger : Ledger := fun key => if key = (386,431,0,0) then some [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-24477271140341506,-21757574346970227),(-1447427376623322,0),(-5439393586742557,0),(1432657010997427,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P386L431S0O0
namespace FifthStrict.CloudRoute.Crop.P386L431S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,7,8,1,4,10,0] [0],.land 386 431 1 0],[0,1,-7,-1997334184947829]⟩
def localLedger : Ledger := fun key => if key = (386,431,1,0) then some [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-1997334184947829,0),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P386L431S1O0
namespace FifthStrict.CloudRoute.Crop.P386L431S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,7,8,1,9,4,10,2,1,3,1,1,1,1,0,0] [0],.land 386 431 2 0],[0,1,-7,-2020438731900150]⟩
def localLedger : Ledger := fun key => if key = (386,431,2,0) then some [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-2020438731900150,0),(-5439393586742557,0),(4305441243766194,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P386L431S2O0
namespace FifthStrict.CloudRoute.Crop.P386L724S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]
def packet : CropRoute.Packet := ⟨#[.land 386 724 0 0,.corner [1,72057594037927936,8,4,7,8,2,1,9,6,10,2,1,5,1,1,8,1,0,0] [0]],[0,1,-7,-7223067637880703]⟩
def localLedger : Ledger := fun key => if key = (386,724,0,0) then some [(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-7223067637880703),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)] else (none)
end FifthStrict.CloudRoute.Crop.P386L724S0O0
namespace FifthStrict.CloudRoute.Crop.P386L967S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-7534522176590841,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,4,0,2,1,10,0] [0],.land 386 967 0 0],[0,1,-5,-7425555241734805]⟩
def localLedger : Ledger := fun key => if key = (386,967,0,0) then some [(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-7425555241734805,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S0O0
namespace FifthStrict.CloudRoute.Crop.P386L967S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 386 967 1 0,.corner [1,72057594037927936,8,11,0,8,2,12,1,6,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,-7,-651650689954180]⟩
def localLedger : Ledger := fun key => if key = (386,967,1,0) then some [(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-651650689954180),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S1O0
namespace FifthStrict.CloudRoute.Crop.P386L967S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,0,8,5,1,10,1,4,0] [0],.land 386 967 3 0],[0,1,-7,-16734099354742412]⟩
def localLedger : Ledger := fun key => if key = (386,967,3,0) then some [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-16734099354742412,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S3O0
namespace FifthStrict.CloudRoute.Crop.P386L967S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,0,7,8,1,10,1,4,0] [0],.land 386 967 4 0],[0,1,-7,-15178027140708404]⟩
def localLedger : Ledger := fun key => if key = (386,967,4,0) then some [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-15178027140708404,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S4O0
namespace FifthStrict.CloudRoute.Crop.P386L967S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 386 967 5 0,.corner [1,72057594037927936,8,11,0,8,2,12,1,6,10,2,0,4,1,1,0,1,0,0] [0]],[0,1,-7,-2287283134717344]⟩
def localLedger : Ledger := fun key => if key = (386,967,5,0) then some [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-2287283134717344),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S5O0
namespace FifthStrict.CloudRoute.Crop.P386L967S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,11,0,2,8,5,1,10,2,1,5,1,1,2,1,0,0] [0],.land 386 967 6 0],[0,1,-7,-15585750625053211]⟩
def localLedger : Ledger := fun key => if key = (386,967,6,0) then some [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-15585750625053211,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S6O0
namespace FifthStrict.CloudRoute.Crop.P386L967S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,0,8,1,10,0] [0],.land 386 967 7 0],[0,1,-7,-14698993299575842]⟩
def localLedger : Ledger := fun key => if key = (386,967,7,0) then some [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-14698993299575842,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S7O0
namespace FifthStrict.CloudRoute.Crop.P386L967S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,0,8,2,1,10,2,1,4,1,1,8,1,0,0] [1,5,0,6,0,0,0],.corner [1,72057594037927936,4,0,8,1,10,0] [0],.corner [1,72057594037927936,4,0,2,1,10,0] [0]],[0,1,-2,162707468296654125,2,-1,66026219018932111]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P386L967S8O0
namespace FifthStrict.CloudRoute.Crop.P386L967S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,0,8,5,1,10,1,4,0] [0],.land 386 967 9 0],[0,1,-7,-15708260064132735]⟩
def localLedger : Ledger := fun key => if key = (386,967,9,0) then some [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-15708260064132735,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S9O0
namespace FifthStrict.CloudRoute.Crop.P386L967S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,11,0,8,5,1,10,2,1,4,1,1,8,1,0,0] [0],.land 386 967 10 0],[0,1,-7,-16356789219113192]⟩
def localLedger : Ledger := fun key => if key = (386,967,10,0) then some [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-16356789219113192,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P386L967S10O0
namespace FifthStrict.CloudRoute.Crop.P386L979S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6996342021120067,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,2,1,10,0] [0],.corner [1,72057594037927936,6,11,8,2,5,1,10,2,0,3,1,1,8,1,0,0] [0],.land 386 979 0 0],[0,1,2,1,-9,1874377988785270,-7,-12083761642873079,-6,-20895178252885200,0,-4,-17151642848002707]⟩
def localLedger : Ledger := fun key => if key = (386,979,0,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-17151642848002707),(-6996342021120067,-6458161865649292),(-20895178252885200,-16318180760227671),(-12083761642873079,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1874377988785270)] else (none)
end FifthStrict.CloudRoute.Crop.P386L979S0O0
namespace FifthStrict.CloudRoute.Crop.P386L979S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-7534522176590841,-6996342021120067),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,11,8,2,1,10,0] [0],.corner [1,72057594037927936,6,11,8,2,5,1,10,2,0,3,1,1,8,1,0,0] [0],.land 386 979 1 0],[0,1,2,1,-9,1437608088283774,-7,-12402955887758829,-6,-20907824360638856,0,-4,-17111991715731456]⟩
def localLedger : Ledger := fun key => if key = (386,979,1,0) then some [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-17111991715731456),(-7534522176590841,-6996342021120067),(-20907824360638856,-16318180760227671),(-12402955887758829,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1437608088283774)] else (none)
end FifthStrict.CloudRoute.Crop.P386L979S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0386Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P386L431S0O0.localLedger,P386L431S0O0.packet,P386L431S0O0.box),(P386L431S1O0.localLedger,P386L431S1O0.packet,P386L431S1O0.box),(P386L431S2O0.localLedger,P386L431S2O0.packet,P386L431S2O0.box),(P386L724S0O0.localLedger,P386L724S0O0.packet,P386L724S0O0.box),(P386L967S0O0.localLedger,P386L967S0O0.packet,P386L967S0O0.box),(P386L967S1O0.localLedger,P386L967S1O0.packet,P386L967S1O0.box),(P386L967S3O0.localLedger,P386L967S3O0.packet,P386L967S3O0.box),(P386L967S4O0.localLedger,P386L967S4O0.packet,P386L967S4O0.box),(P386L967S5O0.localLedger,P386L967S5O0.packet,P386L967S5O0.box),(P386L967S6O0.localLedger,P386L967S6O0.packet,P386L967S6O0.box),(P386L967S7O0.localLedger,P386L967S7O0.packet,P386L967S7O0.box),(P386L967S8O0.localLedger,P386L967S8O0.packet,P386L967S8O0.box),(P386L967S9O0.localLedger,P386L967S9O0.packet,P386L967S9O0.box),(P386L967S10O0.localLedger,P386L967S10O0.packet,P386L967S10O0.box),(P386L979S0O0.localLedger,P386L979S0O0.packet,P386L979S0O0.box),(P386L979S1O0.localLedger,P386L979S1O0.packet,P386L979S1O0.box)]
private theorem batchOK_Part0386Block0000 : CropRoute.batchPackets batchRows_Part0386Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P386L431S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L431S0O0
namespace FifthStrict.CloudRoute.Crop.P386L431S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L431S1O0
namespace FifthStrict.CloudRoute.Crop.P386L431S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L431S2O0
namespace FifthStrict.CloudRoute.Crop.P386L724S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L724S0O0
namespace FifthStrict.CloudRoute.Crop.P386L967S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S0O0
namespace FifthStrict.CloudRoute.Crop.P386L967S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S1O0
namespace FifthStrict.CloudRoute.Crop.P386L967S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S3O0
namespace FifthStrict.CloudRoute.Crop.P386L967S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S4O0
namespace FifthStrict.CloudRoute.Crop.P386L967S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S5O0
namespace FifthStrict.CloudRoute.Crop.P386L967S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S6O0
namespace FifthStrict.CloudRoute.Crop.P386L967S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S7O0
namespace FifthStrict.CloudRoute.Crop.P386L967S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S8O0
namespace FifthStrict.CloudRoute.Crop.P386L967S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S9O0
namespace FifthStrict.CloudRoute.Crop.P386L967S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L967S10O0
namespace FifthStrict.CloudRoute.Crop.P386L979S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L979S0O0
namespace FifthStrict.CloudRoute.Crop.P386L979S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0386Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0386Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P386L979S1O0
