import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P508L89S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(141484755040568805,148558992792597245),(224607048626902978,226375608064910089),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.land 508 89 0 0,.corner [3,36763309299601408,5,0,2,12,9,4,0,27718216929951232,6,9,4,10,0,2,12,0,7576067808375296,5,0,2,12,3,4,0] [9,12,0,4,10,0,0,0,0]],[0,1,-5,7066794892538769]⟩
def localLedger : Ledger := fun key => if key = (508,89,0,0) then some [(0,1179039625338073),(141484755040568805,148558992792597245),(224607048626902978,226375608064910089),(19037877553598947,21757574346970226),(4305441243766194,7066794892538769),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P508L89S0O0
namespace FifthStrict.CloudRoute.Crop.P508L89S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,12,3,9,5,6,4,2,1,5,1,1,12,1,0,0] [0],.land 508 89 1 0,.corner [1,72057594037927936,8,0,2,12,3,9,5,6,4,2,1,5,1,1,12,1,0,0] [0],.corner [3,36763309299601408,5,0,2,12,9,4,0,27718216929951232,6,9,4,10,0,2,12,0,7576067808375296,5,0,2,12,3,4,0] [4,12,0,9,10,0,0,0,0]],[0,1,2,-7,12686013969810498,-7,8677822551241742,3,-5,7208958040392138]⟩
def localLedger : Ledger := fun key => if key = (508,89,1,0) then some [(0,4716158501352293),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,7208958040392138),(16318180760227669,21757574346970226),(8677822551241742,12686013969810498),(5439393586742556,6799241983428195),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P508L89S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0508Block0002 : List (Ledger × CropRoute.Packet × Box) := [(P508L89S0O0.localLedger,P508L89S0O0.packet,P508L89S0O0.box),(P508L89S1O0.localLedger,P508L89S1O0.packet,P508L89S1O0.box)]
private theorem batchOK_Part0508Block0002 : CropRoute.batchPackets batchRows_Part0508Block0002 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P508L89S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0508Block0002 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0508Block0002 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P508L89S0O0
namespace FifthStrict.CloudRoute.Crop.P508L89S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0508Block0002 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0508Block0002 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P508L89S1O0
