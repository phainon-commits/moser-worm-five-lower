import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P270L15888S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,7,0] [0],.corner [1,72057594037927936,8,9,8,2,10,1,4,6,7,2,3,7,1,1,1,1,0,0] [0],.corner [1,72057594037927936,6,9,2,10,1,6,7,1,4,0] [0]],[0,1,2,-7,12916323731298582,-2,134410517288540364]⟩
def localLedger : Ledger := fun key => none
end FifthStrict.CloudRoute.Crop.P270L15888S28O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.land 270 15888 29 0,.corner [1,72057594037927936,6,9,2,10,1,6,7,1,4,0] [0]],[0,1,-7,16461986100649163]⟩
def localLedger : Ledger := fun key => if key = (270,15888,29,0) then some [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16461986100649163),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L15888S29O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S37O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,6,7,12,1,1,0] [0],.land 270 15888 37 0],[0,1,-5,896494468159715]⟩
def localLedger : Ledger := fun key => if key = (270,15888,37,0) then some [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(896494468159715,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L15888S37O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S38O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,6,7,12,0] [0],.land 270 15888 38 0],[0,1,-5,1531747011438683]⟩
def localLedger : Ledger := fun key => if key = (270,15888,38,0) then some [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1531747011438683,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L15888S38O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S39O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,6,7,12,1,1,0] [0],.land 270 15888 39 0],[0,1,-5,607479384808930]⟩
def localLedger : Ledger := fun key => if key = (270,15888,39,0) then some [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(607479384808930,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L15888S39O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S40O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,6,7,12,0] [0],.land 270 15888 40 0],[0,1,-5,977598893129104]⟩
def localLedger : Ledger := fun key => if key = (270,15888,40,0) then some [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-5439393586742557,0),(977598893129104,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L15888S40O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S41O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,3,1,6,7,12,1,1,0] [0],.land 270 15888 41 0],[0,1,-5,768530989787460]⟩
def localLedger : Ledger := fun key => if key = (270,15888,41,0) then some [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-5439393586742557,0),(768530989787460,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)] else (none)
end FifthStrict.CloudRoute.Crop.P270L15888S41O0
namespace FifthStrict.CloudRoute.Crop.P270L16040S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-12238635570170754,-10878787173485114),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-7479166181771017,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,1,6,4,7,12,1,1,0] [0],.land 270 16040 0 0],[0,1,-5,1074221641550502]⟩
def localLedger : Ledger := fun key => if key = (270,16040,0,0) then some [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-12238635570170754,-10878787173485114),(1074221641550502,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-7479166181771017,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L16040S0O0
namespace FifthStrict.CloudRoute.Crop.P270L16040S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,9,2,3,1,6,4,7,12,2,0,4,1,1,2,1,0,0] [0],.land 270 16040 1 0],[0,1,-5,1289651509869755]⟩
def localLedger : Ledger := fun key => if key = (270,16040,1,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(1289651509869755,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L16040S1O0
namespace FifthStrict.CloudRoute.Crop.P270L16040S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,9,2,1,6,4,7,12,2,0,3,1,1,2,1,0,0] [0],.land 270 16040 3 0],[0,1,-5,4460202220785213]⟩
def localLedger : Ledger := fun key => if key = (270,16040,3,0) then some [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(4460202220785213,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L16040S3O0
namespace FifthStrict.CloudRoute.Crop.P270L16156S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,1614540466412322)]
def packet : CropRoute.Packet := ⟨#[.corner [3,1924189167294720,6,1,11,4,12,9,2,0,20388212218949120,6,1,11,4,0,9,2,0,49745192651684096,7,11,4,12,9,2,10,1,0] [0],.land 270 16156 0 0],[0,1,-5,4423493920654471]⟩
def localLedger : Ledger := fun key => if key = (270,16156,0,0) then some [(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(4423493920654471,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,1614540466412322)] else (none)
end FifthStrict.CloudRoute.Crop.P270L16156S0O0
namespace FifthStrict.CloudRoute.Crop.P270L17289S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 270 17289 1 0],[0,1,-5,343361641350130]⟩
def localLedger : Ledger := fun key => if key = (270,17289,1,0) then some [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(343361641350130,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17289S1O0
namespace FifthStrict.CloudRoute.Crop.P270L17289S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 270 17289 2 0],[0,1,-5,392062486856604]⟩
def localLedger : Ledger := fun key => if key = (270,17289,2,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(392062486856604,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17289S2O0
namespace FifthStrict.CloudRoute.Crop.P270L17289S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,5,9,2,1,4,12,0] [0],.land 270 17289 3 0],[0,1,-5,840517967383231]⟩
def localLedger : Ledger := fun key => if key = (270,17289,3,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-8159090380113836,-6799241983428197),(840517967383231,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17289S3O0
namespace FifthStrict.CloudRoute.Crop.P270L17294S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def packet : CropRoute.Packet := ⟨#[.land 270 17294 2 0,.corner [1,72057594037927936,5,9,8,1,4,12,0] [0]],[0,1,-5,8268630533130443]⟩
def localLedger : Ledger := fun key => if key = (270,17294,2,0) then some [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(4305441243766194,8268630533130443),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17294S2O0
namespace FifthStrict.CloudRoute.Crop.P270L17301S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2690900777353871,3229080932824645),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-6119317785085377,-5439393586742557),(1076360310941548,1614540466412322)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,9,9,8,5,1,11,4,7,12,0,1,1,0] [0],.land 270 17301 0 0],[0,1,-7,2244202781545829]⟩
def localLedger : Ledger := fun key => if key = (270,17301,0,0) then some [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(2690900777353871,3229080932824645),(-13598483966856393,-10878787173485114),(2244202781545829,4305441243766194),(-6119317785085377,-5439393586742557),(1076360310941548,1614540466412322)] else (none)
end FifthStrict.CloudRoute.Crop.P270L17301S0O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0270Block0055 : List (Ledger × CropRoute.Packet × Box) := [(P270L15888S28O0.localLedger,P270L15888S28O0.packet,P270L15888S28O0.box),(P270L15888S29O0.localLedger,P270L15888S29O0.packet,P270L15888S29O0.box),(P270L15888S37O0.localLedger,P270L15888S37O0.packet,P270L15888S37O0.box),(P270L15888S38O0.localLedger,P270L15888S38O0.packet,P270L15888S38O0.box),(P270L15888S39O0.localLedger,P270L15888S39O0.packet,P270L15888S39O0.box),(P270L15888S40O0.localLedger,P270L15888S40O0.packet,P270L15888S40O0.box),(P270L15888S41O0.localLedger,P270L15888S41O0.packet,P270L15888S41O0.box),(P270L16040S0O0.localLedger,P270L16040S0O0.packet,P270L16040S0O0.box),(P270L16040S1O0.localLedger,P270L16040S1O0.packet,P270L16040S1O0.box),(P270L16040S3O0.localLedger,P270L16040S3O0.packet,P270L16040S3O0.box),(P270L16156S0O0.localLedger,P270L16156S0O0.packet,P270L16156S0O0.box),(P270L17289S1O0.localLedger,P270L17289S1O0.packet,P270L17289S1O0.box),(P270L17289S2O0.localLedger,P270L17289S2O0.packet,P270L17289S2O0.box),(P270L17289S3O0.localLedger,P270L17289S3O0.packet,P270L17289S3O0.box),(P270L17294S2O0.localLedger,P270L17294S2O0.packet,P270L17294S2O0.box),(P270L17301S0O0.localLedger,P270L17301S0O0.packet,P270L17301S0O0.box)]
private theorem batchOK_Part0270Block0055 : CropRoute.batchPackets batchRows_Part0270Block0055 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P270L15888S28O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L15888S28O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S29O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L15888S29O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S37O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L15888S37O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S38O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L15888S38O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S39O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L15888S39O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S40O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L15888S40O0
namespace FifthStrict.CloudRoute.Crop.P270L15888S41O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L15888S41O0
namespace FifthStrict.CloudRoute.Crop.P270L16040S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L16040S0O0
namespace FifthStrict.CloudRoute.Crop.P270L16040S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L16040S1O0
namespace FifthStrict.CloudRoute.Crop.P270L16040S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L16040S3O0
namespace FifthStrict.CloudRoute.Crop.P270L16156S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L16156S0O0
namespace FifthStrict.CloudRoute.Crop.P270L17289S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17289S1O0
namespace FifthStrict.CloudRoute.Crop.P270L17289S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17289S2O0
namespace FifthStrict.CloudRoute.Crop.P270L17289S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17289S3O0
namespace FifthStrict.CloudRoute.Crop.P270L17294S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17294S2O0
namespace FifthStrict.CloudRoute.Crop.P270L17301S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0270Block0055 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0270Block0055 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P270L17301S0O0
