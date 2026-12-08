import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P256L13085S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,5,1,11,6,12,2,2,6,1,1,5,1,0,0] [0],.land 256 13085 1 0],[0,1,-5,-12686574577892113]⟩
def localLedger : Ledger := fun key => if key = (256,13085,1,0) then some [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12686574577892113,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L13085S1O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,2,5,1,11,6,2,2,5,1,1,1,1,0,0] [0],.land 256 13085 2 0],[0,1,-5,-12686574577892113]⟩
def localLedger : Ledger := fun key => if key = (256,13085,2,0) then some [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12686574577892113,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)] else (none)
end FifthStrict.CloudRoute.Crop.P256L13085S2O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,11,4,0] [0],.corner [1,72057594037927936,9,0,9,2,8,5,1,11,6,4,2,1,5,1,1,2,1,0,2,2,5,1,1,4,1,0,0] [0],.corner [1,72057594037927936,5,0,9,8,1,11,0] [0]],[0,1,2,-3,17685594380071100,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L13085S7O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,4,2,5,1,11,0] [10,0,0],.corner [1,72057594037927936,7,4,2,8,5,1,11,6,2,0,3,1,1,2,1,0,0] [0],.corner [1,72057594037927936,6,4,2,8,5,1,11,2,0,3,1,1,2,1,0,0] [0]],[0,1,2,-3,17685594380071100,-1,70742377520284405]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L13085S8O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,5,1,11,6,2,0,3,1,1,9,1,0,0] [0],.corner [1,72057594037927936,6,0,9,2,5,1,11,1,5,0] [0],.land 256 13085 9 0,.corner [1,72057594037927936,8,0,9,2,8,5,1,11,4,2,1,5,1,1,2,1,0,0] [0]],[0,1,-3,17685594380071100,0,1,-3,17685594380071100,-1,70742377520284405,2,3,-9,-1315027312186152,-5,-11406033309636573]⟩
def localLedger : Ledger := fun key => if key = (256,13085,9,0) then some [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-11406033309636573,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315027312186152)] else (none)
end FifthStrict.CloudRoute.Crop.P256L13085S9O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,1,11,0] [0],.land 256 13085 10 0,.corner [1,72057594037927936,8,0,9,8,2,5,1,11,4,2,1,5,1,1,8,1,0,0] [0]],[0,1,2,-9,-1315043164856840,-5,-12259126768331304]⟩
def localLedger : Ledger := fun key => if key = (256,13085,10,0) then some [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12259126768331304,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)] else (none)
end FifthStrict.CloudRoute.Crop.P256L13085S10O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,0,9,2,1,11,0] [0],.land 256 13085 11 0,.corner [1,72057594037927936,8,0,9,8,2,5,1,11,4,2,1,5,1,1,8,1,0,0] [0]],[0,1,2,-9,-1315043164856840,-5,-12092216880957490]⟩
def localLedger : Ledger := fun key => if key = (256,13085,11,0) then some [(66026219018932111,75458536021636699),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12092216880957490,-8610882487532389),(-9518938776799475,-8159090380113836),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-1315043164856840)] else (none)
end FifthStrict.CloudRoute.Crop.P256L13085S11O0
namespace FifthStrict.CloudRoute.Crop.P256L13097S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(69563337894946331,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-10494513031680099),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,8,5,1,6,4,2,0,4,1,1,9,1,0,0] [0],.corner [1,72057594037927936,5,0,9,8,1,6,0] [0],.land 256 13097 0 0],[0,1,-2,160938908858647015,0,2,-7,-13534599505422216,-5,-10645554035406910]⟩
def localLedger : Ledger := fun key => if key = (256,13097,0,0) then some [(69563337894946331,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10645554035406910,-10494513031680099),(-10878787173485114,-10198862975142295),(-13534599505422216,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)] else (none)
end FifthStrict.CloudRoute.Crop.P256L13097S0O0
namespace FifthStrict.CloudRoute.Crop.P256L13097S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(68384298269608258,70742377520284405),(159170349420639905,162707468296654125),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-10198862975142295),(-13992684042240132,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [4,6324988934696448,5,0,8,1,6,4,0,3808948225517824,5,0,2,1,6,4,0,9094741150207744,6,0,8,5,1,6,4,0,52828915727505920,5,0,2,1,11,4,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P256L13097S3O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0256Block0044 : List (Ledger × CropRoute.Packet × Box) := [(P256L13085S1O0.localLedger,P256L13085S1O0.packet,P256L13085S1O0.box),(P256L13085S2O0.localLedger,P256L13085S2O0.packet,P256L13085S2O0.box),(P256L13085S7O0.localLedger,P256L13085S7O0.packet,P256L13085S7O0.box),(P256L13085S8O0.localLedger,P256L13085S8O0.packet,P256L13085S8O0.box),(P256L13085S9O0.localLedger,P256L13085S9O0.packet,P256L13085S9O0.box),(P256L13085S10O0.localLedger,P256L13085S10O0.packet,P256L13085S10O0.box),(P256L13085S11O0.localLedger,P256L13085S11O0.packet,P256L13085S11O0.box),(P256L13097S0O0.localLedger,P256L13097S0O0.packet,P256L13097S0O0.box),(P256L13097S3O0.localLedger,P256L13097S3O0.packet,P256L13097S3O0.box)]
private theorem batchOK_Part0256Block0044 : CropRoute.batchPackets batchRows_Part0256Block0044 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P256L13085S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13085S1O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13085S2O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13085S7O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13085S8O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13085S9O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S10O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13085S10O0
namespace FifthStrict.CloudRoute.Crop.P256L13085S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13085S11O0
namespace FifthStrict.CloudRoute.Crop.P256L13097S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13097S0O0
namespace FifthStrict.CloudRoute.Crop.P256L13097S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0256Block0044 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0256Block0044 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P256L13097S3O0
