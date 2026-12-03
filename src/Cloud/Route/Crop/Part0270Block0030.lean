import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L8486S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,4,7,0] [0],.land 270 8486 8 0,.corner [2,69741539252075008,7,7,0,8,5,1,6,4,0,2316054785852928,6,4,7,0,8,5,1,0] [0]],[0,1,-9,291986738528908,2,-5,9592389063986171]⟩
def localLedger : Ledger := fun key => if key = (270,8486,8,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9592389063986171),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(291986738528908,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8486S8O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 8486 9 0,.corner [2,69741539252075008,7,7,0,8,5,1,6,4,0,2316054785852928,6,4,7,0,8,5,1,0] [0]],[0,1,-5,9625599688502311]⟩
def localLedger : Ledger := fun key => if key = (270,8486,9,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9625599688502311),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8486S9O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8486 12 0,.corner [2,69741539252075008,7,7,0,8,5,1,6,4,0,2316054785852928,6,4,7,0,8,5,1,0] [0]],[0,1,-5,9625602570806073]⟩
def localLedger : Ledger := fun key => if key = (270,8486,12,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9625602570806073),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8486S12O0
namespace FifthStrict.CloudRoute.Crop.P270L8486S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8486 13 0,.corner [1,72057594037927936,7,0,8,5,1,11,4,7,0] [0],.corner [2,69741539252075008,7,7,0,8,5,1,6,4,0,2316054785852928,6,4,7,0,8,5,1,0] [0]],[0,1,-9,6142065376731233,2,-5,9625583115255682]⟩
def localLedger : Ledger := fun key => if key = (270,8486,13,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-10878787173485114),(8610882487532388,9625583115255682),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6142065376731233)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8486S13O0
namespace FifthStrict.CloudRoute.Crop.P270L8488S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,10,0,2,8,10,1,6,4,7,12,9,2,2,7,1,1,10,1,2,0,3,1,1,10,1,0,0,2,1,5,1,1,9,1,0,0] [0],.land 270 8488 0 0],[0,1,-9,2295643977353565]⟩
def localLedger : Ledger := fun key => if key = (270,8488,0,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2295643977353565,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8488S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8488S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,0,2,8,10,1,6,4,7,9,2,0,4,1,1,2,1,0,2,0,3,1,1,6,1,0,0] [0],.land 270 8488 1 0],[0,1,-9,2351040414498043]⟩
def localLedger : Ledger := fun key => if key = (270,8488,1,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2351040414498043,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8488S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8489S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9149062643003162),(-13598483966856393,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,4,7,2,2,5,1,1,10,1,0,0] [0],.corner [1,72057594037927936,7,0,9,8,10,1,4,7,2,0,3,1,1,9,1,0,0] [0],.land 270 8489 0 0],[0,1,2,-9,1215191515646603,-6,-12907145034970032]⟩
def localLedger : Ledger := fun key => if key = (270,8489,0,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9149062643003162),(-12907145034970032,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(1215191515646603,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8489S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8489S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,4,7,1,5,0] [0],.land 270 8489 6 0],[0,1,-9,389802760707574]⟩
def localLedger : Ledger := fun key => if key = (270,8489,6,0) then some [(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(389802760707574,2152720621883097)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8489S6O0
namespace FifthStrict.CloudRoute.Crop.P270L8493S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 8493 0 0,.corner [1,72057594037927936,7,0,2,8,1,11,4,7,1,5,0] [0]],[0,1,-9,4265889550974716]⟩
def localLedger : Ledger := fun key => if key = (270,8493,0,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4265889550974716)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8493S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8493S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,1,11,4,7,2,2,5,1,1,1,1,0,0] [0],.land 270 8493 1 0,.corner [1,72057594037927936,7,0,2,8,1,11,4,7,1,5,0] [0],.corner [3,61029819489656320,7,7,0,8,5,1,6,4,0,7070324807278080,7,7,0,2,8,1,6,4,2,0,4,1,1,0,1,0,0,3957449740993536,6,4,7,0,2,8,1,2,2,5,1,1,2,1,0,0] [0],.corner [1,72057594037927936,5,0,8,1,4,7,0] [0]],[0,1,2,-9,3409673116154382,2,-8,-3198870065948303,-6,-16258773597399041,3,-5,8906412297960143,4,-4,-14043911226993574]⟩
def localLedger : Ledger := fun key => if key = (270,8493,1,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-14043911226993574),(8610882487532388,8906412297960143),(-16258773597399041,-14958332363542032),(9418152720738549,9687242798473936),(-5439393586742557,-3198870065948303),(2152720621883097,3409673116154382)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8493S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8493S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8493 8 0,.corner [1,72057594037927936,7,0,8,5,1,11,4,7,0] [0]],[0,1,-9,6080560617340159]⟩
def localLedger : Ledger := fun key => if key = (270,8493,8,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6080560617340159)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8493S8O0
namespace FifthStrict.CloudRoute.Crop.P270L8493S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 270 8493 12 0,.corner [1,72057594037927936,8,0,2,8,5,1,11,4,7,1,5,0] [0]],[0,1,-9,6130812862846270]⟩
def localLedger : Ledger := fun key => if key = (270,8493,12,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6130812862846270)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8493S12O0
namespace FifthStrict.CloudRoute.Crop.P270L8495S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 8495 0 0,.corner [1,72057594037927936,6,0,8,1,11,4,7,0] [0],.corner [2,13768159377429504,5,0,8,1,4,7,0,58289434660498432,7,7,0,8,5,1,6,4,0] [0]],[0,1,-9,3899001105171203,2,-5,9109289733397988]⟩
def localLedger : Ledger := fun key => if key = (270,8495,0,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9109289733397988),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3899001105171203)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8495S0O0
namespace FifthStrict.CloudRoute.Crop.P270L8495S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [2,13768159377429504,5,0,8,1,4,7,0,58289434660498432,7,7,0,8,5,1,6,4,0] [0],.land 270 8495 1 0],[0,1,-6,-16114346399941001,0,-5,9432767802249293]⟩
def localLedger : Ledger := fun key => if key = (270,8495,1,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9432767802249293),(-16114346399941001,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8495S1O0
namespace FifthStrict.CloudRoute.Crop.P270L8495S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [2,13768159377429504,5,0,8,1,4,7,0,58289434660498432,7,7,0,8,5,1,6,4,0] [0],.land 270 8495 2 0,.corner [1,72057594037927936,7,0,8,5,1,11,4,7,0] [0],.corner [1,72057594037927936,7,0,8,10,1,11,4,7,1,4,0] [0]],[0,0,1,2,-9,5661306476797402,3,-8,-365956020536663,-7,8643579341403038,-6,-15785599479813643,0,-5,9398266626223933]⟩
def localLedger : Ledger := fun key => if key = (270,8495,2,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9398266626223933),(-15785599479813643,-13598483966856393),(8643579341403038,9687242798473936),(-2719696793371279,-365956020536663),(4305441243766194,5661306476797402)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8495S2O0
namespace FifthStrict.CloudRoute.Crop.P270L8496S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,10,1,4,7,9,2,0,4,1,1,2,1,0,0] [0],.land 270 8496 0 0],[0,1,-9,3138932559227555]⟩
def localLedger : Ledger := fun key => if key = (270,8496,0,0) then some [(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(3138932559227555,4305441243766194)] else (none)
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
end FifthStrict.CloudRoute.Crop.P270L8496S0O0
