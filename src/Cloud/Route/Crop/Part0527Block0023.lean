import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P527L2292S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2292 10 0,.corner [1,72057594037927936,5,2,7,1,11,4,0] [0]],[0,1,-5,10600334292268408]⟩
def localLedger : Ledger := fun key => if key = (527,2292,10,0) then some [(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10600334292268408),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2292S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2292S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [4,11860678027763712,4,2,7,1,5,0,4962783375732480,5,2,7,1,5,0,0,37297507086736896,5,2,7,1,8,5,0,17936625547694848,5,2,7,1,4,0,0] [0],.land 527 2292 11 0,.corner [1,72057594037927936,7,2,7,1,11,5,4,0,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,2,7,1,11,4,0] [0]],[0,1,2,-9,6103799911993331,-7,11545783248665610,3,-5,9827555507312412]⟩
def localLedger : Ledger := fun key => if key = (527,2292,11,0) then some [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-20397725950284588,-19717801751941769),(8610882487532388,9827555507312412),(-13598483966856393,-10878787173485114),(11545783248665610,12916323731298582),(-2719696793371279,0),(4305441243766194,6103799911993331)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2292S11O0
namespace FifthStrict.CloudRoute.Crop.P527L2301S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 2301 6 0,.corner [1,72057594037927936,7,2,9,7,1,11,4,5,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,9399627073599369]⟩
def localLedger : Ledger := fun key => if key = (527,2301,6,0) then some [(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9399627073599369),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2301S6O0
namespace FifthStrict.CloudRoute.Crop.P527L2301S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 527 2301 7 0,.corner [1,72057594037927936,6,2,9,7,1,11,4,2,0,3,1,1,9,1,0,0] [0]],[0,1,-5,9353039677326028]⟩
def localLedger : Ledger := fun key => if key = (527,2301,7,0) then some [(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9353039677326028),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2301S7O0
namespace FifthStrict.CloudRoute.Crop.P527L2301S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2301 10 0,.corner [1,72057594037927936,6,2,7,1,11,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,5871105764718531,1,-5,9547404228604233]⟩
def localLedger : Ledger := fun key => if key = (527,2301,10,0) then some [(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9547404228604233),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-2719696793371279,0),(4305441243766194,5871105764718531)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2301S10O0
namespace FifthStrict.CloudRoute.Crop.P527L2301S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2301 11 0,.corner [1,72057594037927936,7,2,7,1,11,5,4,0,2,0,3,1,1,7,1,0,0] [0],.corner [1,72057594037927936,5,2,7,1,11,4,0] [0]],[0,1,-9,5922466976596886,2,-5,9513994725128547]⟩
def localLedger : Ledger := fun key => if key = (527,2301,11,0) then some [(0,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9513994725128547),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(4305441243766194,5922466976596886)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2301S11O0
namespace FifthStrict.CloudRoute.Crop.P527L2303S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2303 12 0,.corner [1,72057594037927936,6,2,7,1,11,4,5,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,6126260264054953]⟩
def localLedger : Ledger := fun key => if key = (527,2303,12,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-2719696793371279,0),(4305441243766194,6126260264054953)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2303S12O0
namespace FifthStrict.CloudRoute.Crop.P527L2303S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 527 2303 13 0,.corner [1,72057594037927936,6,2,7,1,11,5,4,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,6227138733980231]⟩
def localLedger : Ledger := fun key => if key = (527,2303,13,0) then some [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(4305441243766194,6227138733980231)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2303S13O0
namespace FifthStrict.CloudRoute.Crop.P527L2304S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2304 4 0,.corner [1,72057594037927936,8,2,7,1,11,5,4,12,9,2,2,6,1,1,11,1,0,0] [0]],[0,1,-9,4069624840941731]⟩
def localLedger : Ledger := fun key => if key = (527,2304,4,0) then some [(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4069624840941731)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2304S4O0
namespace FifthStrict.CloudRoute.Crop.P527L2304S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2304 5 0,.corner [1,72057594037927936,7,2,7,1,11,5,4,0,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,3338904632473792]⟩
def localLedger : Ledger := fun key => if key = (527,2304,5,0) then some [(2358079250676146,3537118876014219),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3338904632473792)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2304S5O0
namespace FifthStrict.CloudRoute.Crop.P527L2305S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(3537118876014219,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2305 2 0,.corner [1,72057594037927936,7,2,7,1,11,5,12,9,1,1,0] [0]],[0,1,-9,4303118106934412]⟩
def localLedger : Ledger := fun key => if key = (527,2305,2,0) then some [(3537118876014219,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4303118106934412)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2305S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2305S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(3537118876014219,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2305 3 0,.corner [1,72057594037927936,8,2,7,1,11,5,4,12,9,2,2,6,1,1,11,1,0,0] [0]],[0,1,-9,3742304661176324]⟩
def localLedger : Ledger := fun key => if key = (527,2305,3,0) then some [(3537118876014219,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3742304661176324)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2305S3O0
namespace FifthStrict.CloudRoute.Crop.P527L2311S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2311 1 0,.corner [1,72057594037927936,8,2,7,1,11,5,4,12,9,2,2,6,1,1,11,1,0,0] [0]],[0,1,-9,4027004935796118]⟩
def localLedger : Ledger := fun key => if key = (527,2311,1,0) then some [(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4027004935796118)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2311S1O0
namespace FifthStrict.CloudRoute.Crop.P527L2315S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 527 2315 2 0,.corner [1,72057594037927936,7,2,7,1,11,4,5,12,2,0,3,1,1,7,1,0,0] [0]],[0,1,-9,4246039124969148]⟩
def localLedger : Ledger := fun key => if key = (527,2315,2,0) then some [(0,4716158501352293),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4246039124969148)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2315S2O0
namespace FifthStrict.CloudRoute.Crop.P527L2318S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313477160386760259,313919300246262037),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,2,7,10,1,8,5,4,0,2,0,4,1,1,7,1,0,0] [0],.land 527 2318 0 0],[0,1,-9,2693227517065356]⟩
def localLedger : Ledger := fun key => if key = (527,2318,0,0) then some [(4716158501352293,9432317002704587),(313477160386760259,313919300246262037),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2693227517065356,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2318S0O0
namespace FifthStrict.CloudRoute.Crop.P527L2318S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,2,7,10,1,5,4,0,2,0,3,1,1,7,1,0,0] [0],.land 527 2318 1 0],[0,1,-9,2870251408338333]⟩
def localLedger : Ledger := fun key => if key = (527,2318,1,0) then some [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2870251408338333,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P527L2318S1O0
