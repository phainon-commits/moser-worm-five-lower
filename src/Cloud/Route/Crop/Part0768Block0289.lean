import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L35874S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,10,1,12,0] [0],.corner [1,72057594037927936,8,0,6,2,10,1,11,3,12,0] [0],.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0],.corner [1,72057594037927936,8,0,6,2,10,1,11,3,12,1,1,0] [0],.land 768 35874 3 0],[0,1,2,-9,-538180155470775,-3,2652839157010665,3,4,2,-9,-602921741986031,-6,-10702257597307236,3,-5,-7023866580890673,-5,-7161548466970823]⟩
def localLedger : Ledger := fun key => if key = (768,35874,3,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7161548466970823,-7023866580890673),(-10702257597307236,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-602921741986031)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S3O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35874 4 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,-9,-153704612690423]⟩
def localLedger : Ledger := fun key => if key = (768,35874,4,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-153704612690423)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S4O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35874 5 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,-9,-144473314318224]⟩
def localLedger : Ledger := fun key => if key = (768,35874,5,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-144473314318224)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S5O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,10,1,11,12,1,1,0] [0],.land 768 35874 6 0,.corner [1,72057594037927936,7,0,6,2,10,1,11,12,0] [0]],[0,1,2,-9,-381874984211522,-5,-7501438373440206]⟩
def localLedger : Ledger := fun key => if key = (768,35874,6,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7501438373440206,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-381874984211522)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S6O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35874 7 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,-9,-134504146183077]⟩
def localLedger : Ledger := fun key => if key = (768,35874,7,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-134504146183077)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S7O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-679924198342820,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35874 8 0,.corner [1,72057594037927936,8,0,6,2,7,10,1,11,12,0] [0]],[0,1,-9,-124422568201230]⟩
def localLedger : Ledger := fun key => if key = (768,35874,8,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-679924198342820,0),(-1076360310941549,-124422568201230)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S8O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,6,2,1,11,5,12,0] [0],.land 768 35874 16 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,2,-9,-474042411593554,-5,-7531211850720738]⟩
def localLedger : Ledger := fun key => if key = (768,35874,16,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7531211850720738,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-474042411593554)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S16O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35874 17 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-474131763010162]⟩
def localLedger : Ledger := fun key => if key = (768,35874,17,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-474131763010162)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S17O0
namespace FifthStrict.CloudRoute.Crop.P768L35874S21O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35874 21 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,0] [0]],[0,1,-9,-473797415773826]⟩
def localLedger : Ledger := fun key => if key = (768,35874,21,0) then some [(70742377520284405,71331897332953441),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-1359848396685640,-679924198342820),(-1076360310941549,-473797415773826)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35874S21O0
namespace FifthStrict.CloudRoute.Crop.P768L35875S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(343874275727507463,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8745427526400083,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,3,12,0] [0],.corner [1,72057594037927936,7,0,6,2,1,3,5,12,0] [0]],[0,1,-3,2652839157010665]⟩
def localLedger : Ledger := fun key => none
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
end FifthStrict.CloudRoute.Crop.P768L35875S0O0
namespace FifthStrict.CloudRoute.Crop.P768L35875S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(343763740762632019,343874275727507463),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8745427526400083,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,6,2,1,3,12,0] [0],.corner [1,72057594037927936,7,0,6,2,1,3,5,12,0] [0]],[0,1,-3,2652839157010665]⟩
def localLedger : Ledger := fun key => none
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
end FifthStrict.CloudRoute.Crop.P768L35875S1O0
namespace FifthStrict.CloudRoute.Crop.P768L35875S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35875 2 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,-9,-160191237305717]⟩
def localLedger : Ledger := fun key => if key = (768,35875,2,0) then some [(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10198862975142295,-9518938776799475),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-160191237305717)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35875S2O0
namespace FifthStrict.CloudRoute.Crop.P768L35875S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(5305678314021330,7074237752028440),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 768 35875 6 0,.corner [1,72057594037927936,8,0,6,2,1,11,5,4,12,1,1,0] [0]],[0,1,-9,-1114728097462983]⟩
def localLedger : Ledger := fun key => if key = (768,35875,6,0) then some [(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(5305678314021330,7074237752028440),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-2152720621883098,-1114728097462983)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35875S6O0
namespace FifthStrict.CloudRoute.Crop.P768L35875S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [3,4968707224524288,7,0,6,2,1,11,5,12,0,39818162901503488,8,6,2,7,1,3,5,4,0,0,27270723911900160,6,0,6,2,1,5,12,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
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
end FifthStrict.CloudRoute.Crop.P768L35875S9O0
namespace FifthStrict.CloudRoute.Crop.P768L35875S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(71331897332953441,71921417145622478),(343542670832881130,343984810692382908),(3537118876014220,5305678314021330),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-10198862975142295),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [2,32239431136424704,7,0,6,2,1,11,5,12,0,39818162901503232,8,6,2,7,1,3,5,4,0,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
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
end FifthStrict.CloudRoute.Crop.P768L35875S10O0
namespace FifthStrict.CloudRoute.Crop.P768L35876S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8839014578456656),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 35876 0 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,0] [0]],[0,1,-9,-155841840929588]⟩
def localLedger : Ledger := fun key => if key = (768,35876,0,0) then some [(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(1768559438007110,3537118876014220),(-8499052479285246,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8839014578456656),(-8879972565267777,-8610882487532389),(-2039772595028460,-1359848396685640),(-1076360310941549,-155841840929588)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L35876S0O0
