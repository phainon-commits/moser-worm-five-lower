import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L23421S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23421 3 0,.corner [1,72057594037927936,8,0,5,6,2,10,1,8,4,1,6,0] [0]],[0,1,-7,-9780955140672142]⟩
def localLedger : Ledger := fun key => if key = (768,23421,3,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23421S3O0
namespace FifthStrict.CloudRoute.Crop.P768L23421S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23421 4 0,.corner [1,72057594037927936,6,5,2,10,1,8,4,0] [0]],[0,1,-7,-8794423988186096]⟩
def localLedger : Ledger := fun key => if key = (768,23421,4,0) then some [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8794423988186096),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23421S4O0
namespace FifthStrict.CloudRoute.Crop.P768L23421S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23421 7 0,.corner [1,72057594037927936,6,0,2,10,1,8,4,0] [0]],[0,1,-7,-8613700660035211]⟩
def localLedger : Ledger := fun key => if key = (768,23421,7,0) then some [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8613700660035211),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23421S7O0
namespace FifthStrict.CloudRoute.Crop.P768L23421S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23421 9 0,.corner [1,72057594037927936,7,0,5,2,10,1,8,4,1,5,0] [0]],[0,1,-7,-9042966482693598]⟩
def localLedger : Ledger := fun key => if key = (768,23421,9,0) then some [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-9042966482693598),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23421S9O0
namespace FifthStrict.CloudRoute.Crop.P768L23433S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,4,0] [0],.corner [1,72057594037927936,8,0,6,2,7,10,1,4,12,2,0,4,1,1,6,1,0,0] [0],.land 768 23433 0 0,.corner [1,72057594037927936,8,0,6,2,10,1,8,4,12,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,3,-7,-10344013901060452,-7,-12224143527001830,-6,-13456979785700501,0,-4,-8314926096147929]⟩
def localLedger : Ledger := fun key => if key = (768,23433,0,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8314926096147929),(-8072702332061615,-7534522176590841),(-13456979785700501,-10878787173485114),(-12224143527001830,-10344013901060452),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23433S0O0
namespace FifthStrict.CloudRoute.Crop.P768L23433S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,6,2,1,4,0] [0],.corner [1,72057594037927936,8,0,6,2,7,10,1,4,12,2,0,4,1,1,6,1,0,0] [0],.land 768 23433 1 0,.corner [1,72057594037927936,8,0,6,2,10,1,8,4,12,2,0,4,1,1,6,1,0,0] [0]],[0,1,2,3,-7,-10601788414516093,-7,-12657747937397240,-6,-13575514527892892,0,-4,-8202396633842659]⟩
def localLedger : Ledger := fun key => if key = (768,23433,1,0) then some [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8202396633842659),(-8610882487532389,-8072702332061615),(-13575514527892892,-10878787173485114),(-12657747937397240,-10601788414516093),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23433S1O0
namespace FifthStrict.CloudRoute.Crop.P768L23433S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23433 3 0,.corner [1,72057594037927936,9,0,5,6,2,10,1,8,4,12,2,0,4,1,1,5,1,0,2,0,2,1,1,1,1,0,0] [0]],[0,1,-7,-8850651969965772]⟩
def localLedger : Ledger := fun key => if key = (768,23433,3,0) then some [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8850651969965772),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23433S3O0
namespace FifthStrict.CloudRoute.Crop.P768L23437S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23437 0 0,.corner [1,72057594037927936,6,0,2,10,1,8,4,0] [0]],[0,1,-7,-10603129406341139]⟩
def localLedger : Ledger := fun key => if key = (768,23437,0,0) then some [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-12916323731298583,-10603129406341139),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23437S0O0
namespace FifthStrict.CloudRoute.Crop.P768L23437S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23437 1 0,.corner [1,72057594037927936,7,0,2,10,1,8,4,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-10962432349220280]⟩
def localLedger : Ledger := fun key => if key = (768,23437,1,0) then some [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-12916323731298583,-10962432349220280),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23437S1O0
namespace FifthStrict.CloudRoute.Crop.P768L23437S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23437 2 0,.corner [1,72057594037927936,7,0,2,10,1,8,4,12,2,0,3,1,1,2,1,0,0] [0]],[0,1,-7,-8789836081173701]⟩
def localLedger : Ledger := fun key => if key = (768,23437,2,0) then some [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8789836081173701),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23437S2O0
namespace FifthStrict.CloudRoute.Crop.P768L23445S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,5,6,2,7,10,1,4,2,0,4,1,1,5,1,0,0] [0],.land 768 23445 0 0],[0,1,-7,-11157483609369667]⟩
def localLedger : Ledger := fun key => if key = (768,23445,0,0) then some [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-11157483609369667,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23445S0O0
namespace FifthStrict.CloudRoute.Crop.P768L23445S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,7,10,1,4,0] [0],.land 768 23445 2 0],[0,1,-7,-12362032938952809]⟩
def localLedger : Ledger := fun key => if key = (768,23445,2,0) then some [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12362032938952809,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23445S2O0
namespace FifthStrict.CloudRoute.Crop.P768L23449S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,10,1,4,1,6,0] [0],.land 768 23449 0 0],[0,1,-7,-7532037630748413]⟩
def localLedger : Ledger := fun key => if key = (768,23449,0,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7532037630748413,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23449S0O0
namespace FifthStrict.CloudRoute.Crop.P768L23449S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,10,1,4,1,6,0] [0],.land 768 23449 1 0],[0,1,-7,-7916245839854883]⟩
def localLedger : Ledger := fun key => if key = (768,23449,1,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-7916245839854883,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23449S1O0
namespace FifthStrict.CloudRoute.Crop.P768L23449S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,7,10,1,4,1,6,0] [0],.land 768 23449 2 0],[0,1,-7,-8299590798984779]⟩
def localLedger : Ledger := fun key => if key = (768,23449,2,0) then some [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8299590798984779,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23449S2O0
namespace FifthStrict.CloudRoute.Crop.P768L23449S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 23449 9 0,.corner [1,72057594037927936,7,0,2,10,1,8,5,4,1,4,0] [0]],[0,1,-7,-1038649689677739]⟩
def localLedger : Ledger := fun key => if key = (768,23449,9,0) then some [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-1038649689677739),(-2719696793371279,0),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L23449S9O0
