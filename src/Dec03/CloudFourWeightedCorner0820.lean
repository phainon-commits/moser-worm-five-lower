import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0820
def c26938 : Cut := ⟨26938,[(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f26938 : AnnotatedLeaf := [⟨⟨14027673638665553,[4, 0, 7, 1, 11, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10381982210662523,[7, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47647938188599859,[0, 9, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26938 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))) .done)
def c26939 : Cut := ⟨26939,[(9432317002704587,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f26939 : AnnotatedLeaf := [⟨⟨14027673638665553,[4, 0, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10381982210662523,[7, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨47647938188599859,[0, 9, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t26939 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done)
def c27167 : Cut := ⟨27167,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27167 : AnnotatedLeaf := [⟨⟨24932477937958805,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨25852643903140898,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21272472196828232,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27167 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (0,3) .done .done)) .done) .done))
def c27450 : Cut := ⟨27450,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-60485144435436),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27450 : AnnotatedLeaf := [⟨⟨11426368395019639,[0, 2, 1, 9, 8, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33432354307849001,[0, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27198871335059294,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27450 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done))) .done)
def c27717 : Cut := ⟨27717,[(0,1179039625338073),(122030601222490594,123799160660497704),(1768559438007110,10611356628042660),(-13598483966856393,-12918559768513574),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27717 : AnnotatedLeaf := [⟨⟨38049042564454502,[4, 7, 12, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10043138425961400,[0, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23965413047512033,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27717 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done)) .done))
def c27753 : Cut := ⟨27753,[(0,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12914599393073255),(-10878787173485114,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(6458161865649291,8610882487532388)]⟩
def f27753 : AnnotatedLeaf := [⟨⟨17716602127433767,[12, 0, 8, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨30091841421933876,[0, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨24249150488560292,[0, 2, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 4 true (.side 9 true) .terminal .terminal))⟩]
def t27753 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))) .done)
def c27795 : Cut := ⟨27795,[(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(0,2719696793371278),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27795 : AnnotatedLeaf := [⟨⟨2720187505586676,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13822933572451747,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨55514472959889511,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t27795 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done))
def c27908 : Cut := ⟨27908,[(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f27908 : AnnotatedLeaf := [⟨⟨32320547857593879,[0, 8, 10, 3, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26731557229251437,[0, 2, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13005488951082619,[0, 9, 8, 3, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t27908 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)
def cuts : List Cut := [c26938,c26939,c27167,c27450,c27717,c27753,c27795,c27908]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26938,t26938,c26938.box),(f26939,t26939,c26939.box),(f27167,t27167,c27167.box),(f27450,t27450,c27450.box),(f27717,t27717,c27717.box),(f27753,t27753,c27753.box),(f27795,t27795,c27795.box),(f27908,t27908,c27908.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26938 : FifthStrict.CornerKernel.rawCheck f26938 t26938 c26938.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26938 : StrictCut c26938 := physical c26938 f26938 t26938 check26938
theorem check26939 : FifthStrict.CornerKernel.rawCheck f26939 t26939 c26939.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26939 : StrictCut c26939 := physical c26939 f26939 t26939 check26939
theorem check27167 : FifthStrict.CornerKernel.rawCheck f27167 t27167 c27167.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27167 : StrictCut c27167 := physical c27167 f27167 t27167 check27167
theorem check27450 : FifthStrict.CornerKernel.rawCheck f27450 t27450 c27450.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27450 : StrictCut c27450 := physical c27450 f27450 t27450 check27450
theorem check27717 : FifthStrict.CornerKernel.rawCheck f27717 t27717 c27717.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27717 : StrictCut c27717 := physical c27717 f27717 t27717 check27717
theorem check27753 : FifthStrict.CornerKernel.rawCheck f27753 t27753 c27753.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27753 : StrictCut c27753 := physical c27753 f27753 t27753 check27753
theorem check27795 : FifthStrict.CornerKernel.rawCheck f27795 t27795 c27795.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27795 : StrictCut c27795 := physical c27795 f27795 t27795 check27795
theorem check27908 : FifthStrict.CornerKernel.rawCheck f27908 t27908 c27908.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27908 : StrictCut c27908 := physical c27908 f27908 t27908 check27908
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26938
  · exact area26939
  · exact area27167
  · exact area27450
  · exact area27717
  · exact area27753
  · exact area27795
  · exact area27908
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0820
