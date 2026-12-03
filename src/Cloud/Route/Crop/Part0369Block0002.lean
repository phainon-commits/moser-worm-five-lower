import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P369L506S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 506 1 0,.corner [1,72057594037927936,7,0,9,8,1,3,4,12,1,3,0] [0]],[0,1,-5,-4560330571156556]⟩
def localLedger : Ledger := fun key => if key = (369,506,1,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4560330571156556),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S1O0
namespace FifthStrict.CloudRoute.Crop.P369L506S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 506 2 0,.corner [1,72057594037927936,6,0,8,1,3,4,12,1,1,0] [0]],[0,1,-5,-4380401317691969]⟩
def localLedger : Ledger := fun key => if key = (369,506,2,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4380401317691969),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S2O0
namespace FifthStrict.CloudRoute.Crop.P369L506S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 506 3 0,.corner [1,72057594037927936,7,0,9,8,1,3,4,12,1,3,0] [0]],[0,1,-5,-4623788811921998]⟩
def localLedger : Ledger := fun key => if key = (369,506,3,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4623788811921998),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S3O0
namespace FifthStrict.CloudRoute.Crop.P369L506S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 506 4 0,.corner [1,72057594037927936,6,0,8,1,3,4,12,1,1,0] [0]],[0,1,-5,-4445243064262939]⟩
def localLedger : Ledger := fun key => if key = (369,506,4,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4445243064262939),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S4O0
namespace FifthStrict.CloudRoute.Crop.P369L506S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,2,8,3,1,11,6,12,2,3,7,1,1,1,1,0,0] [0],.land 369 506 5 0],[0,1,-5,-8539146990939810]⟩
def localLedger : Ledger := fun key => if key = (369,506,5,0) then some [(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8539146990939810,-6458161865649292),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S5O0
namespace FifthStrict.CloudRoute.Crop.P369L506S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 506 11 0,.corner [1,72057594037927936,7,0,9,8,1,3,4,12,1,3,0] [0]],[0,1,-5,-4687247052687439]⟩
def localLedger : Ledger := fun key => if key = (369,506,11,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4687247052687439),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S11O0
namespace FifthStrict.CloudRoute.Crop.P369L506S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 506 12 0,.corner [1,72057594037927936,6,0,8,1,3,4,12,1,1,0] [0]],[0,1,-5,-4510084810833909]⟩
def localLedger : Ledger := fun key => if key = (369,506,12,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4510084810833909),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S12O0
namespace FifthStrict.CloudRoute.Crop.P369L506S13O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 506 13 0,.corner [1,72057594037927936,6,0,8,1,3,4,12,0] [0]],[0,1,-5,-4574926557404879]⟩
def localLedger : Ledger := fun key => if key = (369,506,13,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4574926557404879),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L506S13O0
namespace FifthStrict.CloudRoute.Crop.P369L507S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,8,1,6,12,1,5,0] [0],.land 369 507 3 0],[0,1,-5,-8027330547399693]⟩
def localLedger : Ledger := fun key => if key = (369,507,3,0) then some [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8027330547399693,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L507S3O0
namespace FifthStrict.CloudRoute.Crop.P369L507S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,2,8,1,11,6,12,2,1,5,1,1,8,1,0,0] [0],.land 369 507 4 0],[0,1,-5,-8197371337234455]⟩
def localLedger : Ledger := fun key => if key = (369,507,4,0) then some [(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8197371337234455,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L507S4O0
namespace FifthStrict.CloudRoute.Crop.P369L507S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 507 7 0,.corner [1,72057594037927936,7,0,9,8,1,3,4,12,1,3,0] [0]],[0,1,-5,-4687247052687439]⟩
def localLedger : Ledger := fun key => if key = (369,507,7,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4687247052687439),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L507S7O0
namespace FifthStrict.CloudRoute.Crop.P369L507S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 507 8 0,.corner [1,72057594037927936,6,0,8,1,3,4,12,1,1,0] [0]],[0,1,-5,-4510084810833909]⟩
def localLedger : Ledger := fun key => if key = (369,507,8,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4510084810833909),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L507S8O0
namespace FifthStrict.CloudRoute.Crop.P369L507S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]
def packet : CropRoute.Packet := ⟨#[.land 369 507 9 0,.corner [1,72057594037927936,6,0,8,1,3,4,12,0] [0]],[0,1,-5,-4574926557404879]⟩
def localLedger : Ledger := fun key => if key = (369,507,9,0) then some [(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4574926557404879),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L507S9O0
namespace FifthStrict.CloudRoute.Crop.P369L526S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,7,8,3,1,4,2,0,4,1,1,9,1,0,0] [0],.land 369 526 0 0],[0,1,-7,-9717360711053970]⟩
def localLedger : Ledger := fun key => if key = (369,526,0,0) then some [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9717360711053970,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L526S0O0
namespace FifthStrict.CloudRoute.Crop.P369L526S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,7,8,3,1,4,12,2,0,4,1,1,9,1,0,0] [0],.land 369 526 1 0],[0,1,-7,-9717360711053970]⟩
def localLedger : Ledger := fun key => if key = (369,526,1,0) then some [(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9717360711053970,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L526S1O0
namespace FifthStrict.CloudRoute.Crop.P369L526S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,7,8,3,1,4,12,1,1,0] [0],.land 369 526 2 0],[0,1,-7,-10700749431864023]⟩
def localLedger : Ledger := fun key => if key = (369,526,2,0) then some [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10700749431864023,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)] else (none)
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
end FifthStrict.CloudRoute.Crop.P369L526S2O0
