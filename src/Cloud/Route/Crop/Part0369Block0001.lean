import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P369L318S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,7,8,1,11,4,2,0,3,1,1,7,1,0,0] [0],.land 369 318 2 0],[0,1,-7,-14751877808992158]⟩
def localLedger : Ledger := fun key => if key = (369,318,2,0) then some [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-14751877808992158,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L318S2O0
namespace FifthStrict.CloudRoute.Crop.P369L318S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,8,1,11,4,2,0,4,1,1,9,1,0,0] [0],.land 369 318 3 0],[0,1,-7,-14610278151524166]⟩
def localLedger : Ledger := fun key => if key = (369,318,3,0) then some [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-14610278151524166,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L318S3O0
namespace FifthStrict.CloudRoute.Crop.P369L467S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(2652839157010665,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,8,1,6,12,0] [0],.land 369 467 0 0],[0,1,-5,-7326806794289288]⟩
def localLedger : Ledger := fun key => if key = (369,467,0,0) then some [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(2652839157010665,3537118876014220),(14958332363542030,16318180760227669),(-7326806794289288,-6458161865649292),(7479166181771014,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L467S0O0
namespace FifthStrict.CloudRoute.Crop.P369L471S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,8,1,6,12,0] [0],.land 369 471 1 0],[0,1,-5,-8347744006776564]⟩
def localLedger : Ledger := fun key => if key = (369,471,1,0) then some [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-8347744006776564,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L471S1O0
namespace FifthStrict.CloudRoute.Crop.P369L471S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 369 471 3 0,.corner [1,72057594037927936,7,0,7,8,1,3,4,12,1,3,0] [0]],[0,1,-5,-4727610113987785]⟩
def localLedger : Ledger := fun key => if key = (369,471,3,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4727610113987785),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L471S3O0
namespace FifthStrict.CloudRoute.Crop.P369L471S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 369 471 4 0,.corner [1,72057594037927936,7,0,7,8,1,3,4,12,1,3,0] [0]],[0,1,-5,-4780496064555982]⟩
def localLedger : Ledger := fun key => if key = (369,471,4,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4780496064555982),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L471S4O0
namespace FifthStrict.CloudRoute.Crop.P369L486S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3979258735515997,4421398595017775),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9418152720738551,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,3,1,6,12,0] [0],.land 369 486 0 0],[0,1,-5,-8463485796624046]⟩
def localLedger : Ledger := fun key => if key = (369,486,0,0) then some [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3979258735515997,4421398595017775),(14958332363542030,16318180760227669),(-8463485796624046,-7534522176590841),(6799241983428195,8159090380113834),(-9418152720738551,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L486S0O0
namespace FifthStrict.CloudRoute.Crop.P369L492S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-9149062643003164,-8879972565267777),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,3,1,6,12,0] [0],.land 369 492 1 0],[0,1,-5,-7733001216488611]⟩
def localLedger : Ledger := fun key => if key = (369,492,1,0) then some [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7733001216488611,-7534522176590841),(5439393586742556,6799241983428195),(-9149062643003164,-8879972565267777),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L492S1O0
namespace FifthStrict.CloudRoute.Crop.P369L493S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 369 493 6 0,.corner [1,72057594037927936,8,0,7,8,10,1,3,4,12,2,0,4,1,1,7,1,0,0] [0]],[0,1,-5,-5542159965631628]⟩
def localLedger : Ledger := fun key => if key = (369,493,6,0) then some [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5542159965631628),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L493S6O0
namespace FifthStrict.CloudRoute.Crop.P369L493S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 369 493 7 0,.corner [1,72057594037927936,8,0,7,8,10,1,3,4,12,2,0,4,1,1,7,1,0,0] [0]],[0,1,-5,-5594742553728925]⟩
def localLedger : Ledger := fun key => if key = (369,493,7,0) then some [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5594742553728925),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L493S7O0
namespace FifthStrict.CloudRoute.Crop.P369L494S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,6,12,0] [0],.land 369 494 3 0],[0,1,-5,-8449075718968341]⟩
def localLedger : Ledger := fun key => if key = (369,494,3,0) then some [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8449075718968341,-7534522176590841),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L494S3O0
namespace FifthStrict.CloudRoute.Crop.P369L494S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 369 494 12 0,.corner [1,72057594037927936,8,0,7,8,10,1,3,4,12,1,1,0] [0]],[0,1,-5,-5607349029805860]⟩
def localLedger : Ledger := fun key => if key = (369,494,12,0) then some [(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5607349029805860),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L494S12O0
namespace FifthStrict.CloudRoute.Crop.P369L497S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,10,1,6,12,0] [0],.land 369 497 3 0],[0,1,-5,-7491051991835580]⟩
def localLedger : Ledger := fun key => if key = (369,497,3,0) then some [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7491051991835580,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L497S3O0
namespace FifthStrict.CloudRoute.Crop.P369L497S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 369 497 6 0,.corner [1,72057594037927936,8,0,7,8,10,1,3,4,12,2,0,4,1,1,7,1,0,0] [0]],[0,1,-5,-5507809389977807]⟩
def localLedger : Ledger := fun key => if key = (369,497,6,0) then some [(58951981266903670,61310060517579817),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5507809389977807),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L497S6O0
namespace FifthStrict.CloudRoute.Crop.P369L498S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,3,1,6,12,0] [0],.land 369 498 3 0],[0,1,-5,-8350996686571436]⟩
def localLedger : Ledger := fun key => if key = (369,498,3,0) then some [(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8350996686571436,-7534522176590841),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L498S3O0
namespace FifthStrict.CloudRoute.Crop.P369L498S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.land 369 498 9 0,.corner [1,72057594037927936,8,0,7,8,10,1,3,4,12,1,1,0] [0]],[0,1,-5,-5389093062648440]⟩
def localLedger : Ledger := fun key => if key = (369,498,9,0) then some [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5389093062648440),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)] else (none)
theorem topology : CropRoute.packetTopology localLedger packet box = true := by decide +kernel
theorem areaCheck : CropRoute.packetAreaCheck packet box = true := by decide +kernel
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P369L498S9O0
