import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P332L34S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,2719696793371278),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 332 34 0 0,.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,2,2,6,1,1,10,1,0,0] [0]],[0,1,-7,8041292426820482]⟩
def localLedger : Ledger := fun key => if key = (332,34,0,0) then some [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(0,2719696793371278),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(0,8041292426820482),(-5439393586742557,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L34S0O0
namespace FifthStrict.CloudRoute.Crop.P332L34S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,3,1,11,4,2,0,3,1,1,9,1,0,0] [0],.land 332 34 11 0],[0,1,-7,1112170773450577]⟩
def localLedger : Ledger := fun key => if key = (332,34,11,0) then some [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-10878787173485114,-5439393586742557),(1112170773450577,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L34S11O0
namespace FifthStrict.CloudRoute.Crop.P332L34S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,1,11,4,0] [0],.land 332 34 12 0],[0,1,-7,1625559513692602]⟩
def localLedger : Ledger := fun key => if key = (332,34,12,0) then some [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(1625559513692602,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L34S12O0
namespace FifthStrict.CloudRoute.Crop.P332L164S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,8,3,1,4,12,0] [0],.land 332 164 0 0],[0,1,-7,4381766809098988]⟩
def localLedger : Ledger := fun key => if key = (332,164,0,0) then some [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,0),(4381766809098988,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L164S0O0
namespace FifthStrict.CloudRoute.Crop.P332L164S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,8,3,1,4,12,0,2,1,4,1,1,3,1,0,0] [0],.land 332 164 1 0],[0,1,-7,3955300423968975]⟩
def localLedger : Ledger := fun key => if key = (332,164,1,0) then some [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(3955300423968975,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L164S1O0
namespace FifthStrict.CloudRoute.Crop.P332L164S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.land 332 164 2 0,.corner [1,72057594037927936,7,9,2,3,1,6,7,0,2,1,4,1,1,3,1,0,0] [0]],[0,1,-7,13704720999762301]⟩
def localLedger : Ledger := fun key => if key = (332,164,2,0) then some [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,13704720999762301),(-10878787173485114,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L164S2O0
namespace FifthStrict.CloudRoute.Crop.P332L499S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 332 499 1 0],[0,1,-7,3753947727220972]⟩
def localLedger : Ledger := fun key => if key = (332,499,1,0) then some [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3753947727220972,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L499S1O0
namespace FifthStrict.CloudRoute.Crop.P332L621S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 332 621 1 0],[0,1,-7,3968696651276566]⟩
def localLedger : Ledger := fun key => if key = (332,621,1,0) then some [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3968696651276566,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L621S1O0
namespace FifthStrict.CloudRoute.Crop.P332L627S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(7534522176590839,8072702332061613),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-269090077735388,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,0] [0],.land 332 627 0 0],[0,1,-7,5804755132128406]⟩
def localLedger : Ledger := fun key => if key = (332,627,0,0) then some [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,2719696793371278),(7534522176590839,8072702332061613),(-2719696793371279,0),(5804755132128406,8610882487532388),(-2719696793371279,-1359848396685640),(-269090077735388,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L627S0O0
namespace FifthStrict.CloudRoute.Crop.P332L627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,8,5,1,4,0] [0],.land 332 627 1 0],[0,1,-7,4891188058213285]⟩
def localLedger : Ledger := fun key => if key = (332,627,1,0) then some [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(4891188058213285,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L627S1O0
namespace FifthStrict.CloudRoute.Crop.P332L630S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-1359848396685640,0),(-2152720621883098,0)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,5,10,1,4,1,6,0] [0],.land 332 630 1 0],[0,1,-7,3968695930700626]⟩
def localLedger : Ledger := fun key => if key = (332,630,1,0) then some [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(3968695930700626,8610882487532388),(-1359848396685640,0),(-2152720621883098,0)] else (none)
end FifthStrict.CloudRoute.Crop.P332L630S1O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0332Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P332L34S0O0.localLedger,P332L34S0O0.packet,P332L34S0O0.box),(P332L34S11O0.localLedger,P332L34S11O0.packet,P332L34S11O0.box),(P332L34S12O0.localLedger,P332L34S12O0.packet,P332L34S12O0.box),(P332L164S0O0.localLedger,P332L164S0O0.packet,P332L164S0O0.box),(P332L164S1O0.localLedger,P332L164S1O0.packet,P332L164S1O0.box),(P332L164S2O0.localLedger,P332L164S2O0.packet,P332L164S2O0.box),(P332L499S1O0.localLedger,P332L499S1O0.packet,P332L499S1O0.box),(P332L621S1O0.localLedger,P332L621S1O0.packet,P332L621S1O0.box),(P332L627S0O0.localLedger,P332L627S0O0.packet,P332L627S0O0.box),(P332L627S1O0.localLedger,P332L627S1O0.packet,P332L627S1O0.box),(P332L630S1O0.localLedger,P332L630S1O0.packet,P332L630S1O0.box)]
private theorem batchOK_Part0332Block0000 : CropRoute.batchPackets batchRows_Part0332Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P332L34S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L34S0O0
namespace FifthStrict.CloudRoute.Crop.P332L34S11O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L34S11O0
namespace FifthStrict.CloudRoute.Crop.P332L34S12O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L34S12O0
namespace FifthStrict.CloudRoute.Crop.P332L164S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L164S0O0
namespace FifthStrict.CloudRoute.Crop.P332L164S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L164S1O0
namespace FifthStrict.CloudRoute.Crop.P332L164S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L164S2O0
namespace FifthStrict.CloudRoute.Crop.P332L499S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L499S1O0
namespace FifthStrict.CloudRoute.Crop.P332L621S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L621S1O0
namespace FifthStrict.CloudRoute.Crop.P332L627S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L627S0O0
namespace FifthStrict.CloudRoute.Crop.P332L627S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L627S1O0
namespace FifthStrict.CloudRoute.Crop.P332L630S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0332Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0332Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P332L630S1O0
