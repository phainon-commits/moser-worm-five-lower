import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L27520S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,6,7,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,9,0,9,8,2,10,1,11,4,7,2,4,8,1,1,1,1,0,2,1,5,1,1,9,1,0,0] [0]],[0,1,-5,4305441243766194,0,1,-5,4305441243766194,-2,148558992792597245]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L27520S6O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,6,7,2,0,3,1,1,9,1,0,0] [0],.land 270 27520 7 0],[0,1,-5,1598673384205171]⟩
def localLedger : Ledger := fun key => if key = (270,27520,7,0) then some [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1598673384205171,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L27520S7O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,6,7,2,0,3,1,1,9,1,0,0] [0],.land 270 27520 8 0,.corner [1,72057594037927936,5,0,8,1,6,7,0] [0]],[0,1,0,-7,10441947377117401,2,-5,5835295302209502,-5,2217663249085720]⟩
def localLedger : Ledger := fun key => if key = (270,27520,8,0) then some [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(2217663249085720,5835295302209502),(-21757574346970227,-16318180760227671),(8610882487532388,10441947377117401),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L27520S8O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,3,1,11,6,7,2,0,4,1,1,9,1,0,0] [0],.land 270 27520 9 0],[0,1,-5,552789832661964]⟩
def localLedger : Ledger := fun key => if key = (270,27520,9,0) then some [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(552789832661964,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L27520S9O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 270 27520 11 0],[0,1,-7,997725299719838]⟩
def localLedger : Ledger := fun key => if key = (270,27520,11,0) then some [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(997725299719838,8610882487532388),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L27520S11O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 270 27520 14 0],[0,1,-7,2134640650963040]⟩
def localLedger : Ledger := fun key => if key = (270,27520,14,0) then some [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(2134640650963040,8610882487532388),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L27520S14O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,1,11,6,7,2,0,3,1,1,9,1,0,0] [0],.land 270 27520 15 0],[0,1,-5,1505057599182975]⟩
def localLedger : Ledger := fun key => if key = (270,27520,15,0) then some [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1505057599182975,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L27520S15O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,2,1,6,4,0] [0],.corner [1,72057594037927936,7,0,9,2,8,1,6,4,2,0,4,1,1,9,1,0,0] [0]],[0,1,-2,162707468296654125]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L27520S17O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0075 : List (Ledger × CropRoute.Packet × Box) := [(P270L27520S6O0.localLedger,P270L27520S6O0.packet,P270L27520S6O0.box),(P270L27520S7O0.localLedger,P270L27520S7O0.packet,P270L27520S7O0.box),(P270L27520S8O0.localLedger,P270L27520S8O0.packet,P270L27520S8O0.box),(P270L27520S9O0.localLedger,P270L27520S9O0.packet,P270L27520S9O0.box),(P270L27520S11O0.localLedger,P270L27520S11O0.packet,P270L27520S11O0.box),(P270L27520S14O0.localLedger,P270L27520S14O0.packet,P270L27520S14O0.box),(P270L27520S15O0.localLedger,P270L27520S15O0.packet,P270L27520S15O0.box),(P270L27520S17O0.localLedger,P270L27520S17O0.packet,P270L27520S17O0.box)]
private theorem batchOK_Part0270Block0075 : CropRoute.batchPackets batchRows_Part0270Block0075 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L27520S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S6O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S7O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S8O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S9O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S11O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S14O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S14O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S15O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S15O0
namespace FifthStrict.CloudRoute.Crop.P270L27520S17O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0075 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0075 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L27520S17O0
