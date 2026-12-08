import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P625L1792S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8879972565267777),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,2,1,11,5,12,1,2,0] [0],.land 625 1792 1 0],[0,1,-6,458959316009535]⟩
def localLedger : Ledger := fun key => if key = (625,1792,1,0) then some [(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(458959316009535,2719696793371278),(-9149062643003164,-8879972565267777),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1792S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,1,11,3,4,12,2,2,6,1,1,1,1,0,0] [0],.land 625 1797 0 0],[0,1,-7,-10353860571285736]⟩
def localLedger : Ledger := fun key => if key = (625,1797,0,0) then some [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(11218749272656522,11558711371827932),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10353860571285736,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1797S0O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,1,11,4,12,1,2,0] [0],.land 625 1797 1 0],[0,1,-7,-10618523790731403]⟩
def localLedger : Ledger := fun key => if key = (625,1797,1,0) then some [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(1359848396685639,2719696793371278),(-10618523790731403,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1797S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,1,11,4,12,1,2,0] [0],.land 625 1797 2 0],[0,1,-7,-9842433238753423]⟩
def localLedger : Ledger := fun key => if key = (625,1797,2,0) then some [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-9842433238753423,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1797S2O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,10,1,3,4,2,0,3,1,1,9,1,0,0] [0],.land 625 1797 4 0],[0,1,-7,-9934925645884567]⟩
def localLedger : Ledger := fun key => if key = (625,1797,4,0) then some [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-9934925645884567,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1797S4O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,7,10,1,11,4,1,6,0] [0],.land 625 1797 8 0],[0,1,-7,-10426736739591934]⟩
def localLedger : Ledger := fun key => if key = (625,1797,8,0) then some [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-10426736739591934,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1797S8O0
namespace FifthStrict.CloudRoute.Crop.P625L1798S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5381801554707744,-5112711476972357),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,6,7,2,1,3,4,12,2,0,4,1,1,6,1,0,0] [0],.land 625 1798 1 0],[0,1,-7,-10299759009106119]⟩
def localLedger : Ledger := fun key => if key = (625,1798,1,0) then some [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5381801554707744,-5112711476972357),(2719696793371278,4079545190056917),(-10299759009106119,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1798S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1799S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,1,11,4,12,1,1,0] [0],.land 625 1799 0 0],[0,1,-7,-10607774959428765]⟩
def localLedger : Ledger := fun key => if key = (625,1799,0,0) then some [(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-10607774959428765,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1799S0O0
namespace FifthStrict.CloudRoute.Crop.P625L1823S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,309940041510746038),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8159090380113834),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 1823 3 0,.corner [1,72057594037927936,7,0,2,7,1,11,5,12,1,1,0] [0]],[0,1,-6,8115188930658258]⟩
def localLedger : Ledger := fun key => if key = (625,1823,3,0) then some [(58951981266903670,61310060517579817),(309497901651244261,309940041510746038),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8115188930658258),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1823S3O0
namespace FifthStrict.CloudRoute.Crop.P625L1829S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8159090380113834),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 1829 0 0,.corner [1,72057594037927936,7,0,2,7,1,11,5,12,1,1,0] [0]],[0,1,-6,8096526013802434]⟩
def localLedger : Ledger := fun key => if key = (625,1829,0,0) then some [(60131020892241743,61310060517579817),(310824321229749594,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8096526013802434),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1829S0O0
namespace FifthStrict.CloudRoute.Crop.P625L1829S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8159090380113834),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 625 1829 1 0,.corner [1,72057594037927936,7,0,2,7,1,11,5,12,1,1,0] [0]],[0,1,-6,8032606604435150]⟩
def localLedger : Ledger := fun key => if key = (625,1829,1,0) then some [(60131020892241743,61310060517579817),(310382181370247816,310824321229749594),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6189071787913905,-5919981710178518),(5439393586742556,8032606604435150),(-9687242798473938,-9418152720738551),(0,2719696793371278),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1829S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(0,3537118876014220),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,34943114538610432,4,0,2,1,5,0,37114479499317504,6,0,7,10,1,3,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L1843S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,10,1,3,4,1,3,0] [0],.land 625 1843 2 0],[0,1,-7,-9879006070607373]⟩
def localLedger : Ledger := fun key => if key = (625,1843,2,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-9879006070607373,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1843S2O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,10,1,11,4,12,2,1,5,1,1,10,1,0,0] [0],.land 625 1843 4 0],[0,1,-7,-10582832943828477]⟩
def localLedger : Ledger := fun key => if key = (625,1843,4,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10582832943828477,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1843S4O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [2,37622628490298112,6,0,9,7,1,3,4,0,34434965547629824,4,0,2,1,5,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P625L1843S5O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,10,1,11,4,0] [0],.land 625 1843 8 0],[0,1,-7,-10523628262839094]⟩
def localLedger : Ledger := fun key => if key = (625,1843,8,0) then some [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10523628262839094,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P625L1843S8O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0625Block0009 : List (Ledger × CropRoute.Packet × Box) := [(P625L1792S1O0.localLedger,P625L1792S1O0.packet,P625L1792S1O0.box),(P625L1797S0O0.localLedger,P625L1797S0O0.packet,P625L1797S0O0.box),(P625L1797S1O0.localLedger,P625L1797S1O0.packet,P625L1797S1O0.box),(P625L1797S2O0.localLedger,P625L1797S2O0.packet,P625L1797S2O0.box),(P625L1797S4O0.localLedger,P625L1797S4O0.packet,P625L1797S4O0.box),(P625L1797S8O0.localLedger,P625L1797S8O0.packet,P625L1797S8O0.box),(P625L1798S1O0.localLedger,P625L1798S1O0.packet,P625L1798S1O0.box),(P625L1799S0O0.localLedger,P625L1799S0O0.packet,P625L1799S0O0.box),(P625L1823S3O0.localLedger,P625L1823S3O0.packet,P625L1823S3O0.box),(P625L1829S0O0.localLedger,P625L1829S0O0.packet,P625L1829S0O0.box),(P625L1829S1O0.localLedger,P625L1829S1O0.packet,P625L1829S1O0.box),(P625L1843S1O0.localLedger,P625L1843S1O0.packet,P625L1843S1O0.box),(P625L1843S2O0.localLedger,P625L1843S2O0.packet,P625L1843S2O0.box),(P625L1843S4O0.localLedger,P625L1843S4O0.packet,P625L1843S4O0.box),(P625L1843S5O0.localLedger,P625L1843S5O0.packet,P625L1843S5O0.box),(P625L1843S8O0.localLedger,P625L1843S8O0.packet,P625L1843S8O0.box)]
private theorem batchOK_Part0625Block0009 : CropRoute.batchPackets batchRows_Part0625Block0009 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P625L1792S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1792S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1797S0O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1797S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1797S2O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1797S4O0
namespace FifthStrict.CloudRoute.Crop.P625L1797S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1797S8O0
namespace FifthStrict.CloudRoute.Crop.P625L1798S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1798S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1799S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1799S0O0
namespace FifthStrict.CloudRoute.Crop.P625L1823S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1823S3O0
namespace FifthStrict.CloudRoute.Crop.P625L1829S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1829S0O0
namespace FifthStrict.CloudRoute.Crop.P625L1829S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1829S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1843S1O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1843S2O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1843S4O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1843S5O0
namespace FifthStrict.CloudRoute.Crop.P625L1843S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0625Block0009 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0625Block0009 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P625L1843S8O0
