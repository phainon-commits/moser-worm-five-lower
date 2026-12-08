import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P609L1437S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32187475289548288,7,2,1,3,8,4,5,0,0,39870118748379648,6,2,1,3,4,5,0,0] [0],.land 609 1437 2 0],[0,1,-5,-5925148239671037]⟩
def localLedger : Ledger := fun key => if key = (609,1437,2,0) then some [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-5925148239671037,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1437S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1485S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [4,27368213058490368,4,2,1,5,0,0,1373667376286720,5,2,7,3,5,0,0,36505186719264512,6,5,0,6,2,7,1,2,2,5,1,1,2,1,0,0,6810526883886336,5,0,2,3,4,5,0] [6,2,0,8,0,0,0],.land 609 1485 0 0],[0,1,-9,-7575404773144199]⟩
def localLedger : Ledger := fun key => if key = (609,1485,0,0) then some [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-7575404773144199,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1485S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1485S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,3,5,0] [0],.land 609 1485 1 0],[0,1,-9,-7471992037636607]⟩
def localLedger : Ledger := fun key => if key = (609,1485,1,0) then some [(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-7471992037636607,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1485S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1707S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,7,1,4,2,2,5,1,1,7,1,0,0] [0],.land 609 1707 0 0],[0,1,-7,-8271524366107006]⟩
def localLedger : Ledger := fun key => if key = (609,1707,0,0) then some [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8271524366107006,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1707S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1707S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,2,7,1,4,2,2,5,1,1,7,1,0,0] [0],.land 609 1707 1 0],[0,1,-7,-8170876480482649]⟩
def localLedger : Ledger := fun key => if key = (609,1707,1,0) then some [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8170876480482649,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1707S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1800S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,4,12,2,2,5,1,1,7,1,0,0] [0],.land 609 1800 0 0,.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,2,6,1,1,7,1,0,0] [0]],[0,1,-7,-7487951353564127,2,-6,4541108487371000]⟩
def localLedger : Ledger := fun key => if key = (609,1800,0,0) then some [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(0,4541108487371000),(-7487951353564127,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1800S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1800S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,4,12,2,2,5,1,1,7,1,0,0] [0],.land 609 1800 1 0,.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,2,6,1,1,7,1,0,0] [0]],[0,1,-7,-7942059031767090,2,-6,4332195507856537]⟩
def localLedger : Ledger := fun key => if key = (609,1800,1,0) then some [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,4332195507856537),(-7942059031767090,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1800S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1803S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3767261088295421),(0,679924198342819),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,9,6,2,7,1,3,4,12,2,1,6,1,1,6,1,2,0,3,1,1,6,1,0,0,0] [0],.land 609 1803 0 0],[0,1,-7,-8505284245197627]⟩
def localLedger : Ledger := fun key => if key = (609,1803,0,0) then some [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3767261088295421),(0,679924198342819),(-8505284245197627,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1803S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1803S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1803 2 0,.corner [1,72057594037927936,7,0,9,2,10,1,8,5,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,-2208395201340561]⟩
def localLedger : Ledger := fun key => if key = (609,1803,2,0) then some [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2208395201340561),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1803S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1803S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1803 3 0,.corner [1,72057594037927936,7,0,9,2,10,1,8,5,1,6,0] [0]],[0,1,-7,-843712280526932]⟩
def localLedger : Ledger := fun key => if key = (609,1803,3,0) then some [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-4305441243766195,-843712280526932),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1803S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1811S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(0,7074237752028440),(6459279884256785,6799241983428195),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1811 2 0,.corner [1,72057594037927936,5,0,2,7,1,5,0] [0]],[0,1,-7,-4513810188445670]⟩
def localLedger : Ledger := fun key => if key = (609,1811,2,0) then some [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(0,7074237752028440),(6459279884256785,6799241983428195),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4513810188445670),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1811S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1811S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(6119317785085375,6459279884256785),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1811 3 0,.corner [1,72057594037927936,8,0,9,2,7,1,3,5,12,2,1,5,1,1,2,1,0,0] [0]],[0,1,-7,-4749977511753098]⟩
def localLedger : Ledger := fun key => if key = (609,1811,3,0) then some [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(0,7074237752028440),(6119317785085375,6459279884256785),(-3767261088295421,-3498171010560034),(0,2719696793371278),(-6458161865649292,-4749977511753098),(-2719696793371279,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1811S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,7,1,3,4,12,2,2,6,1,1,7,1,0,0] [0],.land 609 1821 0 0],[0,1,-7,-8385464716103539]⟩
def localLedger : Ledger := fun key => if key = (609,1821,0,0) then some [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8385464716103539,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1821S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,7,1,11,4,2,2,5,1,1,7,1,0,0] [0],.corner [1,72057594037927936,8,9,2,7,1,3,5,4,0,2,0,4,1,1,2,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,3,5,4,2,0,4,1,1,9,1,0,0] [0],.land 609 1821 2 0,.corner [1,72057594037927936,8,0,9,2,7,1,11,5,4,2,2,6,1,1,7,1,0,0] [0]],[0,1,2,3,-9,-2576902060706168,-8,-4344541856018996,-7,-8465164738565129,4,-6,4736994174459345]⟩
def localLedger : Ledger := fun key => if key = (609,1821,2,0) then some [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,4736994174459345),(-8465164738565129,-4305441243766195),(-4344541856018996,0),(-2576902060706168,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1821S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1821 3 0,.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,2,6,1,1,7,1,0,0] [0]],[0,1,-6,4888105434340343]⟩
def localLedger : Ledger := fun key => if key = (609,1821,3,0) then some [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,4888105434340343),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1821S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.land 609 1821 4 0,.corner [1,72057594037927936,6,0,9,2,1,5,12,2,2,5,1,1,1,1,0,0] [0],.corner [1,72057594037927936,8,0,9,2,7,1,5,4,12,2,2,6,1,1,7,1,0,0] [0]],[0,1,-7,-4726641659923915,2,-6,4737838689461470]⟩
def localLedger : Ledger := fun key => if key = (609,1821,4,0) then some [(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,4737838689461470),(-8610882487532389,-4726641659923915),(-5439393586742557,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P609L1821S4O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0609Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P609L1437S2O0.localLedger,P609L1437S2O0.packet,P609L1437S2O0.box),(P609L1485S0O0.localLedger,P609L1485S0O0.packet,P609L1485S0O0.box),(P609L1485S1O0.localLedger,P609L1485S1O0.packet,P609L1485S1O0.box),(P609L1707S0O0.localLedger,P609L1707S0O0.packet,P609L1707S0O0.box),(P609L1707S1O0.localLedger,P609L1707S1O0.packet,P609L1707S1O0.box),(P609L1800S0O0.localLedger,P609L1800S0O0.packet,P609L1800S0O0.box),(P609L1800S1O0.localLedger,P609L1800S1O0.packet,P609L1800S1O0.box),(P609L1803S0O0.localLedger,P609L1803S0O0.packet,P609L1803S0O0.box),(P609L1803S2O0.localLedger,P609L1803S2O0.packet,P609L1803S2O0.box),(P609L1803S3O0.localLedger,P609L1803S3O0.packet,P609L1803S3O0.box),(P609L1811S2O0.localLedger,P609L1811S2O0.packet,P609L1811S2O0.box),(P609L1811S3O0.localLedger,P609L1811S3O0.packet,P609L1811S3O0.box),(P609L1821S0O0.localLedger,P609L1821S0O0.packet,P609L1821S0O0.box),(P609L1821S2O0.localLedger,P609L1821S2O0.packet,P609L1821S2O0.box),(P609L1821S3O0.localLedger,P609L1821S3O0.packet,P609L1821S3O0.box),(P609L1821S4O0.localLedger,P609L1821S4O0.packet,P609L1821S4O0.box)]
private theorem batchOK_Part0609Block0002 : CropRoute.batchPackets batchRows_Part0609Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P609L1437S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1437S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1485S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1485S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1485S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1485S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1707S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1707S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1707S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1707S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1800S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1800S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1800S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1800S1O0
namespace FifthStrict.CloudRoute.Crop.P609L1803S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1803S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1803S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1803S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1803S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1803S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1811S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1811S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1811S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1811S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1821S0O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1821S2O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1821S3O0
namespace FifthStrict.CloudRoute.Crop.P609L1821S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0609Block0002 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0609Block0002 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P609L1821S4O0
