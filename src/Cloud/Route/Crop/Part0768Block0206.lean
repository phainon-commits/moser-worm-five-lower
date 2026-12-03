import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L29799S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29799 17 0,.corner [1,72057594037927936,9,0,9,6,2,7,1,11,12,4,2,0,4,1,1,9,1,0,2,2,5,1,1,12,1,0,0] [0]],[0,1,-9,-137591093511661]⟩
def localLedger : Ledger := fun key => if key = (768,29799,17,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-137591093511661)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29799S17O0
namespace FifthStrict.CloudRoute.Crop.P768L29799S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29799 18 0,.corner [1,72057594037927936,9,0,9,6,2,7,1,11,12,4,2,0,4,1,1,9,1,0,2,2,5,1,1,12,1,0,0] [0]],[0,1,-9,-137597578695125]⟩
def localLedger : Ledger := fun key => if key = (768,29799,18,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-137597578695125)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29799S18O0
namespace FifthStrict.CloudRoute.Crop.P768L29810S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(75311156068469439,75458536021636699),(348406209287400683,348516744252276127),(6189958033024885,7074237752028440),(-17338067057741901,-16998104958570491),(-8341792409797002,-8274519890363156),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,10,0,9,6,2,7,1,11,3,12,4,1,3,0] [0],.land 768 29810 0 0],[0,1,-7,-10223486766392913]⟩
def localLedger : Ledger := fun key => if key = (768,29810,0,0) then some [(75311156068469439,75458536021636699),(348406209287400683,348516744252276127),(6189958033024885,7074237752028440),(-17338067057741901,-16998104958570491),(-8341792409797002,-8274519890363156),(-13598483966856393,-12918559768513574),(-10223486766392913,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29810S0O0
namespace FifthStrict.CloudRoute.Crop.P768L29813S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,1,11,4,0] [0],.land 768 29813 15 0],[0,1,0,-9,-2432112413550116,-7,-10748043713134876]⟩
def localLedger : Ledger := fun key => if key = (768,29813,15,0) then some [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10748043713134876,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2432112413550116)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29813S15O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 1 0,.corner [1,72057594037927936,7,0,6,2,7,1,12,4,1,3,0] [0]],[0,1,-9,-819016701898254]⟩
def localLedger : Ledger := fun key => if key = (768,29816,1,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-819016701898254)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S1O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 7 0,.corner [1,72057594037927936,7,0,6,2,7,1,12,4,1,3,0] [0]],[0,1,-9,-853422041323543]⟩
def localLedger : Ledger := fun key => if key = (768,29816,7,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-853422041323543)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S7O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 12 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,4,1,4,0] [0]],[0,1,-9,-2811226871334045]⟩
def localLedger : Ledger := fun key => if key = (768,29816,12,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2811226871334045)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S12O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 13 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,4,1,4,0] [0]],[0,1,-9,-2274079301185834]⟩
def localLedger : Ledger := fun key => if key = (768,29816,13,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2274079301185834)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S13O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 14 0,.corner [1,72057594037927936,9,9,6,2,7,1,11,12,4,0,2,0,4,1,1,6,1,0,2,1,4,1,1,12,1,0,0] [0]],[0,1,-9,-601258652715636]⟩
def localLedger : Ledger := fun key => if key = (768,29816,14,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-601258652715636)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S14O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 15 0,.corner [1,72057594037927936,9,0,9,6,2,7,1,11,12,4,1,4,0] [0]],[0,1,-9,-171890508273715]⟩
def localLedger : Ledger := fun key => if key = (768,29816,15,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-171890508273715)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S15O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S20O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 20 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,3,0] [0]],[0,1,-9,-208093684670251]⟩
def localLedger : Ledger := fun key => if key = (768,29816,20,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-208093684670251)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S20O0
namespace FifthStrict.CloudRoute.Crop.P768L29816S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29816 21 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,1,3,0] [0]],[0,1,-9,-242364276394689]⟩
def localLedger : Ledger := fun key => if key = (768,29816,21,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-242364276394689)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29816S21O0
namespace FifthStrict.CloudRoute.Crop.P768L29817S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.land 768 29817 10 0,.corner [1,72057594037927936,8,0,9,6,2,7,1,11,4,0] [0]],[0,1,-9,-2228378213319159]⟩
def localLedger : Ledger := fun key => if key = (768,29817,10,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2228378213319159)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29817S10O0
namespace FifthStrict.CloudRoute.Crop.P768L29817S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29817 12 0,.corner [1,72057594037927936,9,9,6,2,7,1,11,12,4,0,2,0,4,1,1,6,1,0,2,1,4,1,1,12,1,0,0] [0]],[0,1,-9,-327202725887125]⟩
def localLedger : Ledger := fun key => if key = (768,29817,12,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-327202725887125)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29817S12O0
namespace FifthStrict.CloudRoute.Crop.P768L29817S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29817 13 0,.corner [1,72057594037927936,9,0,9,6,2,7,1,11,12,4,2,0,4,1,1,9,1,0,2,0,3,1,1,1,1,0,0] [0]],[0,1,-9,-145026716640435]⟩
def localLedger : Ledger := fun key => if key = (768,29817,13,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-145026716640435)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29817S13O0
namespace FifthStrict.CloudRoute.Crop.P768L29817S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 29817 17 0,.corner [1,72057594037927936,8,0,6,2,7,1,11,12,4,0] [0]],[0,1,-9,-181616121741014]⟩
def localLedger : Ledger := fun key => if key = (768,29817,17,0) then some [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-181616121741014)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L29817S17O0
