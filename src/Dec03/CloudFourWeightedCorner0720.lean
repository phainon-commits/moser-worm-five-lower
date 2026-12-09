import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0720
def c29682 : Cut := ⟨29682,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29682 : AnnotatedLeaf := [⟨⟨32915219869753696,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5111364792597380,[2, 7, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30634843311309698,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3396166064267159,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29682 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done))
def c29790 : Cut := ⟨29790,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29790 : AnnotatedLeaf := [⟨⟨3880828324070024,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14210695806211356,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17233357672851192,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36732712234795361,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29790 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))
def c29811 : Cut := ⟨29811,[(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(16318180760227669,21290620961478123),(8610882487532388,10763603109415485),(18357953355256127,19037877553598947),(15069044353181679,15607224508652453),(0,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f29811 : AnnotatedLeaf := [⟨⟨5446977144111890,[0, 9, 2, 3, 8, 5, 4, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11170367651298836,[0, 9, 1, 8, 5, 4, 12]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13333243061679322,[0, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42107006180837886,[0, 9, 7, 3, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t29811 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done))
def c29813 : Cut := ⟨29813,[(4716158501352293,9432317002704587),(254672559073023850,268821034577080730),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4671849065417475,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]⟩
def f29813 : AnnotatedLeaf := [⟨⟨19727525509926020,[0, 9, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨36854667767149515,[0, 9, 7, 10, 1, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7737700380426199,[0, 9, 7, 3, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7737700380426199,[0, 7, 10, 1, 5]⟩,.terminal⟩]
def t29813 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done)))
def c29838 : Cut := ⟨29838,[(63668139768255964,64847179393594037),(311266461089251372,318340698841279812),(7074237752028440,7958517471031995),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11523559966088374,-9687242798473938),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]⟩
def f29838 : AnnotatedLeaf := [⟨⟨28948394511085095,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨948695800475653,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨23331277204099147,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18829226522268040,[0, 9, 2, 3, 5]⟩,.terminal⟩]
def t29838 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)
def c29865 : Cut := ⟨29865,[(11790396253380733,14148475504056880),(261746796825052290,265283915701066510),(3537118876014220,10611356628042660),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,9362082184801847),(0,2719696793371278),(0,2152720621883097)]⟩
def f29865 : AnnotatedLeaf := [⟨⟨25880029293844774,[5, 0, 9, 2, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18872427120734778,[0, 9, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2777965806502078,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24527171816846304,[0, 7, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t29865 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)
def c29913 : Cut := ⟨29913,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-5439393586742557),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f29913 : AnnotatedLeaf := [⟨⟨33024598253471688,[9, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32353038626745581,[9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2959014330574856,[2, 7, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3720942827135810,[9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t29913 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done))
def c29920 : Cut := ⟨29920,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29920 : AnnotatedLeaf := [⟨⟨24515754291070994,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27698326226284611,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6054387497745732,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13789126022826597,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29920 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)
def cuts : List Cut := [c29682,c29790,c29811,c29813,c29838,c29865,c29913,c29920]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29682,t29682,c29682.box),(f29790,t29790,c29790.box),(f29811,t29811,c29811.box),(f29813,t29813,c29813.box),(f29838,t29838,c29838.box),(f29865,t29865,c29865.box),(f29913,t29913,c29913.box),(f29920,t29920,c29920.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29682 : FifthStrict.CornerKernel.rawCheck f29682 t29682 c29682.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29682 : StrictCut c29682 := physical c29682 f29682 t29682 check29682
theorem check29790 : FifthStrict.CornerKernel.rawCheck f29790 t29790 c29790.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29790 : StrictCut c29790 := physical c29790 f29790 t29790 check29790
theorem check29811 : FifthStrict.CornerKernel.rawCheck f29811 t29811 c29811.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29811 : StrictCut c29811 := physical c29811 f29811 t29811 check29811
theorem check29813 : FifthStrict.CornerKernel.rawCheck f29813 t29813 c29813.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29813 : StrictCut c29813 := physical c29813 f29813 t29813 check29813
theorem check29838 : FifthStrict.CornerKernel.rawCheck f29838 t29838 c29838.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29838 : StrictCut c29838 := physical c29838 f29838 t29838 check29838
theorem check29865 : FifthStrict.CornerKernel.rawCheck f29865 t29865 c29865.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29865 : StrictCut c29865 := physical c29865 f29865 t29865 check29865
theorem check29913 : FifthStrict.CornerKernel.rawCheck f29913 t29913 c29913.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29913 : StrictCut c29913 := physical c29913 f29913 t29913 check29913
theorem check29920 : FifthStrict.CornerKernel.rawCheck f29920 t29920 c29920.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29920 : StrictCut c29920 := physical c29920 f29920 t29920 check29920
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29682
  · exact area29790
  · exact area29811
  · exact area29813
  · exact area29838
  · exact area29865
  · exact area29913
  · exact area29920
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0720
