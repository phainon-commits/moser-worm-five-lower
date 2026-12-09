import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0079
def c33039 : Cut := ⟨33039,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-7534522176590841,-6996342021120067),(-339962099171410,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33039 : AnnotatedLeaf := [⟨⟨7944109855006892,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25662812443588162,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38450671739332880,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33039 : CornerProof.Search := (.branch (0,3) .done .done)
def c33055 : Cut := ⟨33055,[(56593902016227524,61310060517579817),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5112711476972357,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-5112711476972357),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33055 : AnnotatedLeaf := [⟨⟨24223441780159440,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41994298952448124,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5839853305320370,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t33055 : CornerProof.Search := (.branch (2,0) .done .done)
def c33128 : Cut := ⟨33128,[(9432317002704587,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(0,2152720621883097)]⟩
def f33128 : AnnotatedLeaf := [⟨⟨46223830979659875,[0, 9, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16535180331175444,[0, 9, 7, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9298582727092615,[0, 9, 7, 3, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t33128 : CornerProof.Search := (.branch (2,3) .done .done)
def c33167 : Cut := ⟨33167,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33167 : AnnotatedLeaf := [⟨⟨19088588138372145,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21974526049701034,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30994479849854755,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33167 : CornerProof.Search := (.branch (2,0) .done .done)
def c33195 : Cut := ⟨33195,[(63668139768255964,64847179393594037),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33195 : AnnotatedLeaf := [⟨⟨41966654272668255,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3959605000521613,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26131334764738066,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33195 : CornerProof.Search := (.branch (2,0) .done .done)
def c33264 : Cut := ⟨33264,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f33264 : AnnotatedLeaf := [⟨⟨37147521035394251,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9871403788134992,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25038669214398691,[2, 10, 1, 11, 5, 4, 12, 0, 9]⟩,(.cut 1 6 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t33264 : CornerProof.Search := (.branch (0,3) .done .done)
def c33285 : Cut := ⟨33285,[(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12378143575827809,-11839963420357035),(2379734694199868,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33285 : AnnotatedLeaf := [⟨⟨19004138746918509,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46221523335210811,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6831931955798615,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33285 : CornerProof.Search := (.branch (0,3) .done .done)
def c33302 : Cut := ⟨33302,[(9432317002704587,14148475504056880),(247598321320995409,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f33302 : AnnotatedLeaf := [⟨⟨22054382026770648,[0, 9, 2, 1, 11, 5, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨16543199764931113,[0, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33460012246226173,[0, 9, 7, 8, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩]
def t33302 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c33039,c33055,c33128,c33167,c33195,c33264,c33285,c33302]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33039,t33039,c33039.box),(f33055,t33055,c33055.box),(f33128,t33128,c33128.box),(f33167,t33167,c33167.box),(f33195,t33195,c33195.box),(f33264,t33264,c33264.box),(f33285,t33285,c33285.box),(f33302,t33302,c33302.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33039 : FifthStrict.CornerKernel.rawCheck f33039 t33039 c33039.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33039 : StrictCut c33039 := physical c33039 f33039 t33039 check33039
theorem check33055 : FifthStrict.CornerKernel.rawCheck f33055 t33055 c33055.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33055 : StrictCut c33055 := physical c33055 f33055 t33055 check33055
theorem check33128 : FifthStrict.CornerKernel.rawCheck f33128 t33128 c33128.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33128 : StrictCut c33128 := physical c33128 f33128 t33128 check33128
theorem check33167 : FifthStrict.CornerKernel.rawCheck f33167 t33167 c33167.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33167 : StrictCut c33167 := physical c33167 f33167 t33167 check33167
theorem check33195 : FifthStrict.CornerKernel.rawCheck f33195 t33195 c33195.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33195 : StrictCut c33195 := physical c33195 f33195 t33195 check33195
theorem check33264 : FifthStrict.CornerKernel.rawCheck f33264 t33264 c33264.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33264 : StrictCut c33264 := physical c33264 f33264 t33264 check33264
theorem check33285 : FifthStrict.CornerKernel.rawCheck f33285 t33285 c33285.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33285 : StrictCut c33285 := physical c33285 f33285 t33285 check33285
theorem check33302 : FifthStrict.CornerKernel.rawCheck f33302 t33302 c33302.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33302 : StrictCut c33302 := physical c33302 f33302 t33302 check33302
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33039
  · exact area33055
  · exact area33128
  · exact area33167
  · exact area33195
  · exact area33264
  · exact area33285
  · exact area33302
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0079
