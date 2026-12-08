import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L790S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(148558992792597245,155633230544625685),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,31778502902863872,4,9,2,1,4,0,40279091135064064,5,4,9,8,1,3,0] [6,0,2,10,0,0,0],.corner [2,36181457894765824,5,9,2,1,3,4,0,35876136143162112,4,9,2,1,4,0] [0],.corner [3,4637102074741760,6,9,8,5,1,3,4,0,38518367391034624,5,4,9,8,1,3,0,28902124572151552,5,4,9,8,5,1,0] [0],.corner [1,72057594037927936,5,4,9,8,1,3,0] [0]],[0,1,-5,-3229080932824647,2,-6,-19037877553598949,3,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L790S0O0
namespace FifthStrict.CloudRoute.Crop.P256L790S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,4,9,8,5,1,3,1,3,0] [0],.land 256 790 1 0],[0,1,-7,-10630991195651845]⟩
def localLedger : Ledger := fun key => if key = (256,790,1,0) then some [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-10630991195651845,-8610882487532389),(-8839014578456656,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L790S1O0
namespace FifthStrict.CloudRoute.Crop.P256L790S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,3,4,0] [0],.land 256 790 2 0],[0,1,-7,-10675455054628889]⟩
def localLedger : Ledger := fun key => if key = (256,790,2,0) then some [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-10675455054628889,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L790S2O0
namespace FifthStrict.CloudRoute.Crop.P256L974S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-17221764975064777,-15069044353181680),(-5779355685913967,-5439393586742557),(-4574531321501583,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,56773472513933312,6,5,1,0,4,9,8,0,15284121523994624,5,4,9,2,10,1,0] [0],.corner [1,72057594037927936,7,4,9,8,5,1,6,0,2,0,3,1,1,9,1,0,0] [0]],[0,1,-2,157401789982632795]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L974S0O0
namespace FifthStrict.CloudRoute.Crop.P256L1998S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 256 1998 0 0,.corner [1,72057594037927936,7,9,8,2,10,1,6,4,2,0,3,1,1,8,1,0,0] [0]],[0,1,-7,-9472969454538992]⟩
def localLedger : Ledger := fun key => if key = (256,1998,0,0) then some [(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-9472969454538992),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L1998S0O0
namespace FifthStrict.CloudRoute.Crop.P256L2008S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,8,5,1,4,0] [0],.land 256 2008 0 0],[0,1,-7,-12469173934375923]⟩
def localLedger : Ledger := fun key => if key = (256,2008,0,0) then some [(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12469173934375923,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L2008S0O0
namespace FifthStrict.CloudRoute.Crop.P256L2008S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,10,1,4,0] [0],.corner [2,54870290396944640,4,9,2,1,4,0,17187303640983296,5,9,2,10,1,4,0] [10,0,4,0,0],.corner [1,72057594037927936,5,9,8,10,1,4,0] [6,0,2,10,0,12,0,0,0]],[0,1,-3,3537118876014220,2,1,-3,3537118876014220,-2,159170349420639905]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L2008S1O0
namespace FifthStrict.CloudRoute.Crop.P256L3100S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,9,8,5,1,0] [0],.land 256 3100 0 0,.corner [2,57881442901520128,4,9,2,1,4,0,14176151136407808,5,9,2,10,1,4,0] [0]],[0,1,-7,-14374170636019789,2,-5,-6329492943431405]⟩
def localLedger : Ledger := fun key => if key = (256,3100,0,0) then some [(68384298269608258,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6329492943431405),(-19037877553598949,-16318180760227671),(-14374170636019789,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)] else (none)
end FifthStrict.CloudRoute.Crop.P256L3100S0O0
namespace FifthStrict.CloudRoute.Crop.P256L3100S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,55520968827937792,4,9,2,1,4,0,16536625209990144,5,9,2,10,1,4,0] [10,0,0],.corner [2,57881442901520128,4,9,2,1,4,0,14176151136407808,5,9,2,10,1,4,0] [0],.corner [2,60206251268156160,4,9,2,1,4,0,11851342769771776,5,4,9,8,10,1,0] [2,6,0,4,0,10,0,9,0,8,0,0,0]],[0,1,-3,10611356628042660,2,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L3100S1O0
namespace FifthStrict.CloudRoute.Crop.P256L3100S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [2,12224295382435584,5,4,9,8,10,1,0,59833298655492352,4,9,2,1,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L3100S4O0
namespace FifthStrict.CloudRoute.Crop.P256L3119S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,5,1,4,0,1,2,0] [0],.corner [1,72057594037927936,6,9,8,10,1,4,0,2,0,3,1,1,8,1,0,0] [0],.corner [3,44104910265315072,4,9,2,1,4,0,12465039935129600,5,9,2,1,4,0,0,15487643837483264,5,9,2,10,1,4,0] [10,0,9,0,4,0,0]],[0,1,2,-3,10611356628042660,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L3119S0O0
namespace FifthStrict.CloudRoute.Crop.P256L3119S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,37291604964130048,4,9,2,1,4,0,16694035032651776,5,9,2,1,4,0,0,18071954041146112,5,9,2,10,1,4,0] [10,0,9,0,4,0,2,12,0,0,0],.corner [3,44104910265315072,4,9,2,1,4,0,12465039935129600,5,9,2,1,4,0,0,15487643837483264,5,9,2,10,1,4,0] [10,0,9,0,4,0,0],.corner [3,46384849264004608,4,9,2,1,4,0,12836372386961664,5,9,2,1,4,0,0,12836372386961664,5,9,8,10,1,4,0] [0]],[0,1,-3,10611356628042660,2,1,-3,10611356628042660,-2,152096111668611465]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L3119S1O0
namespace FifthStrict.CloudRoute.Crop.P256L3119S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]
def packet : CropRoute.Packet := ⟨#[.corner [3,47787635806033408,4,9,2,1,4,0,12134979115947264,5,9,2,1,4,0,0,12134979115947264,5,9,8,10,1,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L3119S2O0
namespace FifthStrict.CloudRoute.Crop.P256L3287S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 256 3287 2 0,.corner [1,72057594037927936,7,9,8,2,1,6,12,4,2,0,3,1,1,8,1,0,0] [0]],[0,1,-7,-10477636782868445]⟩
def localLedger : Ledger := fun key => if key = (256,3287,2,0) then some [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10477636782868445),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L3287S2O0
namespace FifthStrict.CloudRoute.Crop.P256L3287S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,10,1,3,4,0] [0],.corner [3,8876621284339968,6,9,8,10,1,3,4,0,57311411497060096,5,9,8,1,6,12,0,5869561256527872,5,9,8,10,1,4,0] [9,0,2,12,0,0,0],.corner [3,49573440198704896,5,9,8,1,6,12,0,21245186209038336,6,9,8,10,1,6,12,2,1,4,1,1,10,1,0,0,1238967630184704,6,9,8,5,1,6,12,2,1,4,1,1,5,1,0,0] [0],.corner [3,541287562801664,6,3,4,9,8,10,1,0,28223574725388032,5,9,8,1,6,12,0,43292731749738240,5,9,8,1,3,4,0] [6,0,0],.corner [1,72057594037927936,5,4,9,8,1,3,0] [0],.land 256 3287 4 0],[0,1,2,-2,153864671106618575,-7,-10960612534682853,3,-1,68384298269608258,4,-1,70742377520284405,5,-7,-9004901338067123]⟩
def localLedger : Ledger := fun key => if key = (256,3287,4,0) then some [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-9004901338067123,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L3287S4O0
namespace FifthStrict.CloudRoute.Crop.P256L3287S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,10,1,3,4,0] [0],.land 256 3287 5 0],[0,1,-7,-10728975832600560]⟩
def localLedger : Ledger := fun key => if key = (256,3287,5,0) then some [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-10728975832600560,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L3287S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0001 : List (Ledger × CropRoute.Packet × Box) := [(P256L790S0O0.localLedger,P256L790S0O0.packet,P256L790S0O0.box),(P256L790S1O0.localLedger,P256L790S1O0.packet,P256L790S1O0.box),(P256L790S2O0.localLedger,P256L790S2O0.packet,P256L790S2O0.box),(P256L974S0O0.localLedger,P256L974S0O0.packet,P256L974S0O0.box),(P256L1998S0O0.localLedger,P256L1998S0O0.packet,P256L1998S0O0.box),(P256L2008S0O0.localLedger,P256L2008S0O0.packet,P256L2008S0O0.box),(P256L2008S1O0.localLedger,P256L2008S1O0.packet,P256L2008S1O0.box),(P256L3100S0O0.localLedger,P256L3100S0O0.packet,P256L3100S0O0.box),(P256L3100S1O0.localLedger,P256L3100S1O0.packet,P256L3100S1O0.box),(P256L3100S4O0.localLedger,P256L3100S4O0.packet,P256L3100S4O0.box),(P256L3119S0O0.localLedger,P256L3119S0O0.packet,P256L3119S0O0.box),(P256L3119S1O0.localLedger,P256L3119S1O0.packet,P256L3119S1O0.box),(P256L3119S2O0.localLedger,P256L3119S2O0.packet,P256L3119S2O0.box),(P256L3287S2O0.localLedger,P256L3287S2O0.packet,P256L3287S2O0.box),(P256L3287S4O0.localLedger,P256L3287S4O0.packet,P256L3287S4O0.box),(P256L3287S5O0.localLedger,P256L3287S5O0.packet,P256L3287S5O0.box)]
private theorem batchOK_Part0256Block0001 : CropRoute.batchPackets batchRows_Part0256Block0001 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L790S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L790S0O0
namespace FifthStrict.CloudRoute.Crop.P256L790S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L790S1O0
namespace FifthStrict.CloudRoute.Crop.P256L790S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L790S2O0
namespace FifthStrict.CloudRoute.Crop.P256L974S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L974S0O0
namespace FifthStrict.CloudRoute.Crop.P256L1998S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L1998S0O0
namespace FifthStrict.CloudRoute.Crop.P256L2008S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L2008S0O0
namespace FifthStrict.CloudRoute.Crop.P256L2008S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L2008S1O0
namespace FifthStrict.CloudRoute.Crop.P256L3100S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3100S0O0
namespace FifthStrict.CloudRoute.Crop.P256L3100S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3100S1O0
namespace FifthStrict.CloudRoute.Crop.P256L3100S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3100S4O0
namespace FifthStrict.CloudRoute.Crop.P256L3119S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3119S0O0
namespace FifthStrict.CloudRoute.Crop.P256L3119S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3119S1O0
namespace FifthStrict.CloudRoute.Crop.P256L3119S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3119S2O0
namespace FifthStrict.CloudRoute.Crop.P256L3287S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3287S2O0
namespace FifthStrict.CloudRoute.Crop.P256L3287S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3287S4O0
namespace FifthStrict.CloudRoute.Crop.P256L3287S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0001 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0001 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L3287S5O0
