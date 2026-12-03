import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P768L34682S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34682 2 0,.corner [1,72057594037927936,8,9,6,2,7,1,11,12,0,2,0,4,1,1,6,1,0,0] [0]],[0,1,-9,-226437386384486]⟩
def localLedger : Ledger := fun key => if key = (768,34682,2,0) then some [(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-226437386384486)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34682S2O0
namespace FifthStrict.CloudRoute.Crop.P768L34691S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34691 1 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-14364681371460]⟩
def localLedger : Ledger := fun key => if key = (768,34691,1,0) then some [(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-14364681371460)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34691S1O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 2 0,.corner [1,72057594037927936,7,9,6,2,7,1,12,0,2,1,4,1,1,2,1,0,0] [0]],[0,1,-9,-78411632680192]⟩
def localLedger : Ledger := fun key => if key = (768,34703,2,0) then some [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-78411632680192)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S2O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 3 0,.corner [1,72057594037927936,7,9,6,2,7,1,12,0,2,1,4,1,1,2,1,0,0] [0]],[0,1,-9,-67977693063500]⟩
def localLedger : Ledger := fun key => if key = (768,34703,3,0) then some [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-67977693063500)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S3O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 6 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-58711086470222]⟩
def localLedger : Ledger := fun key => if key = (768,34703,6,0) then some [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-58711086470222)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S6O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 7 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-48066738678940]⟩
def localLedger : Ledger := fun key => if key = (768,34703,7,0) then some [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-48066738678940)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S7O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 15 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-38317346205608]⟩
def localLedger : Ledger := fun key => if key = (768,34703,15,0) then some [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-38317346205608)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S15O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S16O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 16 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-27458266784092]⟩
def localLedger : Ledger := fun key => if key = (768,34703,16,0) then some [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-27458266784092)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S16O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 17 0,.corner [1,72057594037927936,8,0,6,2,7,10,1,11,12,1,1,0] [0]],[0,1,-9,-17668522058099]⟩
def localLedger : Ledger := fun key => if key = (768,34703,17,0) then some [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-17668522058099)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S17O0
namespace FifthStrict.CloudRoute.Crop.P768L34703S18O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34703 18 0,.corner [1,72057594037927936,7,0,6,2,10,1,11,12,1,1,0] [0]],[0,1,-9,-6592549278530]⟩
def localLedger : Ledger := fun key => if key = (768,34703,18,0) then some [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-6592549278530)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34703S18O0
namespace FifthStrict.CloudRoute.Crop.P768L34705S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34705 1 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0]],[0,1,-9,-131262275027310]⟩
def localLedger : Ledger := fun key => if key = (768,34705,1,0) then some [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-131262275027310)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34705S1O0
namespace FifthStrict.CloudRoute.Crop.P768L34705S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34705 2 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0]],[0,1,-9,-135409910140133]⟩
def localLedger : Ledger := fun key => if key = (768,34705,2,0) then some [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-135409910140133)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34705S2O0
namespace FifthStrict.CloudRoute.Crop.P768L34705S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34705 9 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0]],[0,1,-9,-111348438338988]⟩
def localLedger : Ledger := fun key => if key = (768,34705,9,0) then some [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-111348438338988)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34705S9O0
namespace FifthStrict.CloudRoute.Crop.P768L34705S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34705 10 0,.corner [1,72057594037927936,6,0,6,2,1,11,12,1,1,0] [0]],[0,1,-9,-115580380836836]⟩
def localLedger : Ledger := fun key => if key = (768,34705,10,0) then some [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-115580380836836)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34705S10O0
namespace FifthStrict.CloudRoute.Crop.P768L34709S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34709 2 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-30276439286916]⟩
def localLedger : Ledger := fun key => if key = (768,34709,2,0) then some [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-30276439286916)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34709S2O0
namespace FifthStrict.CloudRoute.Crop.P768L34709S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 768 34709 11 0,.corner [1,72057594037927936,7,0,6,2,7,1,11,12,1,1,0] [0]],[0,1,-9,-9198872454881]⟩
def localLedger : Ledger := fun key => if key = (768,34709,11,0) then some [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-9198872454881)] else (none)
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
end FifthStrict.CloudRoute.Crop.P768L34709S11O0
