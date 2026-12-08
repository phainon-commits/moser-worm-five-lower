import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P302L169S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,8253277377366513),(129104838974519034,130873398412526144),(3537118876014220,7074237752028440),(-679924198342820,0),(6458161865649291,8610882487532388),(0,339962099171409),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,6,4,1,5,0] [0],.land 302 169 0 0],[0,1,-7,6700397879526593]⟩
def localLedger : Ledger := fun key => if key = (302,169,0,0) then some [(7074237752028440,8253277377366513),(129104838974519034,130873398412526144),(3537118876014220,7074237752028440),(-679924198342820,0),(6458161865649291,8610882487532388),(0,339962099171409),(6700397879526593,8610882487532388),(-2719696793371279,0),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L169S0O0
namespace FifthStrict.CloudRoute.Crop.P302L264S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(7534522176590839,8610882487532388),(0,679924198342819),(9149062643003162,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,8,10,1,6,4,0] [0],.land 302 264 0 0],[0,1,-9,170305961780821]⟩
def localLedger : Ledger := fun key => if key = (302,264,0,0) then some [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(7534522176590839,8610882487532388),(0,679924198342819),(9149062643003162,9687242798473936),(-2719696793371279,0),(170305961780821,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L264S0O0
namespace FifthStrict.CloudRoute.Crop.P302L266S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,1,6,4,0] [0],.land 302 266 3 0],[0,1,-9,607151522756057]⟩
def localLedger : Ledger := fun key => if key = (302,266,3,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(607151522756057,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L266S3O0
namespace FifthStrict.CloudRoute.Crop.P302L266S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,1,11,6,4,0] [0],.land 302 266 4 0],[0,1,-9,455603593855189]⟩
def localLedger : Ledger := fun key => if key = (302,266,4,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(455603593855189,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P302L266S4O0
namespace FifthStrict.CloudRoute.Crop.P302L282S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-1359848396685640,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 302 282 0 0],[0,1,-9,807837686759210]⟩
def localLedger : Ledger := fun key => if key = (302,282,0,0) then some [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-1359848396685640,0),(807837686759210,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L282S0O0
namespace FifthStrict.CloudRoute.Crop.P302L282S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 302 282 1 0],[0,1,-9,762586958855272]⟩
def localLedger : Ledger := fun key => if key = (302,282,1,0) then some [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(762586958855272,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L282S1O0
namespace FifthStrict.CloudRoute.Crop.P302L285S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(8072702332061613,8610882487532388),(0,679924198342819),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 302 285 0 0],[0,1,-9,411279526610579]⟩
def localLedger : Ledger := fun key => if key = (302,285,0,0) then some [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(8072702332061613,8610882487532388),(0,679924198342819),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(411279526610579,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L285S0O0
namespace FifthStrict.CloudRoute.Crop.P302L285S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 302 285 1 0],[0,1,-9,377101168606509]⟩
def localLedger : Ledger := fun key => if key = (302,285,1,0) then some [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(377101168606509,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L285S1O0
namespace FifthStrict.CloudRoute.Crop.P302L285S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,10,1,6,4,0] [0],.land 302 285 3 0],[0,1,-9,306089850834012]⟩
def localLedger : Ledger := fun key => if key = (302,285,3,0) then some [(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(306089850834012,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L285S3O0
namespace FifthStrict.CloudRoute.Crop.P302L310S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-2039772595028460,-1359848396685640),(6996342021120065,7534522176590839),(0,679924198342819),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,2,10,1,6,4,0] [0],.land 302 310 0 0],[0,1,-9,12515683508447]⟩
def localLedger : Ledger := fun key => if key = (302,310,0,0) then some [(4716158501352293,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-2039772595028460,-1359848396685640),(6996342021120065,7534522176590839),(0,679924198342819),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(12515683508447,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L310S0O0
namespace FifthStrict.CloudRoute.Crop.P302L325S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-1359848396685640,0),(6458161865649291,7534522176590839),(0,1359848396685639),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [3,36127079704301312,6,9,1,11,6,4,0,0,35593743014361856,6,2,1,6,4,7,0,0,336771319264768,6,4,0,2,8,1,6,0] [0]],[0]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P302L325S4O0
namespace FifthStrict.CloudRoute.Crop.P302L339S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-679924198342820,0),(6996342021120065,7534522176590839),(1359848396685639,2039772595028458),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,5,0] [0],.land 302 339 0 0],[0,1,-9,506234862305939]⟩
def localLedger : Ledger := fun key => if key = (302,339,0,0) then some [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-679924198342820,0),(6996342021120065,7534522176590839),(1359848396685639,2039772595028458),(8610882487532388,9687242798473936),(-2719696793371279,0),(506234862305939,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L339S0O0
namespace FifthStrict.CloudRoute.Crop.P302L351S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,1,6,4,0] [0],.land 302 351 6 0],[0,1,-9,505586343959598]⟩
def localLedger : Ledger := fun key => if key = (302,351,6,0) then some [(0,2358079250676146),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(505586343959598,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L351S6O0
namespace FifthStrict.CloudRoute.Crop.P302L352S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,679924198342819),(9149062643003162,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,2,10,1,6,4,7,1,5,0] [0],.land 302 352 0 0],[0,1,-9,74392260084756]⟩
def localLedger : Ledger := fun key => if key = (302,352,0,0) then some [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,679924198342819),(9149062643003162,9687242798473936),(-2719696793371279,0),(74392260084756,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L352S0O0
namespace FifthStrict.CloudRoute.Crop.P302L352S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,1,6,4,0] [0],.land 302 352 6 0],[0,1,-9,343704635497750]⟩
def localLedger : Ledger := fun key => if key = (302,352,6,0) then some [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(343704635497750,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L352S6O0
namespace FifthStrict.CloudRoute.Crop.P302L363S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,9,1,6,4,7,0,1,1,0] [0],.land 302 363 5 0],[0,1,-9,398853194518738]⟩
def localLedger : Ledger := fun key => if key = (302,363,5,0) then some [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(398853194518738,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P302L363S5O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0302Block0000 : List (Ledger × CropRoute.Packet × Box) := [(P302L169S0O0.localLedger,P302L169S0O0.packet,P302L169S0O0.box),(P302L264S0O0.localLedger,P302L264S0O0.packet,P302L264S0O0.box),(P302L266S3O0.localLedger,P302L266S3O0.packet,P302L266S3O0.box),(P302L266S4O0.localLedger,P302L266S4O0.packet,P302L266S4O0.box),(P302L282S0O0.localLedger,P302L282S0O0.packet,P302L282S0O0.box),(P302L282S1O0.localLedger,P302L282S1O0.packet,P302L282S1O0.box),(P302L285S0O0.localLedger,P302L285S0O0.packet,P302L285S0O0.box),(P302L285S1O0.localLedger,P302L285S1O0.packet,P302L285S1O0.box),(P302L285S3O0.localLedger,P302L285S3O0.packet,P302L285S3O0.box),(P302L310S0O0.localLedger,P302L310S0O0.packet,P302L310S0O0.box),(P302L325S4O0.localLedger,P302L325S4O0.packet,P302L325S4O0.box),(P302L339S0O0.localLedger,P302L339S0O0.packet,P302L339S0O0.box),(P302L351S6O0.localLedger,P302L351S6O0.packet,P302L351S6O0.box),(P302L352S0O0.localLedger,P302L352S0O0.packet,P302L352S0O0.box),(P302L352S6O0.localLedger,P302L352S6O0.packet,P302L352S6O0.box),(P302L363S5O0.localLedger,P302L363S5O0.packet,P302L363S5O0.box)]
private theorem batchOK_Part0302Block0000 : CropRoute.batchPackets batchRows_Part0302Block0000 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P302L169S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L169S0O0
namespace FifthStrict.CloudRoute.Crop.P302L264S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L264S0O0
namespace FifthStrict.CloudRoute.Crop.P302L266S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L266S3O0
namespace FifthStrict.CloudRoute.Crop.P302L266S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L266S4O0
namespace FifthStrict.CloudRoute.Crop.P302L282S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L282S0O0
namespace FifthStrict.CloudRoute.Crop.P302L282S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L282S1O0
namespace FifthStrict.CloudRoute.Crop.P302L285S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L285S0O0
namespace FifthStrict.CloudRoute.Crop.P302L285S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L285S1O0
namespace FifthStrict.CloudRoute.Crop.P302L285S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L285S3O0
namespace FifthStrict.CloudRoute.Crop.P302L310S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L310S0O0
namespace FifthStrict.CloudRoute.Crop.P302L325S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L325S4O0
namespace FifthStrict.CloudRoute.Crop.P302L339S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L339S0O0
namespace FifthStrict.CloudRoute.Crop.P302L351S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L351S6O0
namespace FifthStrict.CloudRoute.Crop.P302L352S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L352S0O0
namespace FifthStrict.CloudRoute.Crop.P302L352S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L352S6O0
namespace FifthStrict.CloudRoute.Crop.P302L363S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0302Block0000 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0302Block0000 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P302L363S5O0
