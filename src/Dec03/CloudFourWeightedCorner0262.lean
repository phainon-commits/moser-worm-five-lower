import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0262
def c7088 : Cut := ⟨7088,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7088 : AnnotatedLeaf := [⟨⟨9876928866344041,[4, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22588344723319977,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨39592320448263917,[8, 0, 2, 6, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩]
def t7088 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c7095 : Cut := ⟨7095,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7095 : AnnotatedLeaf := [⟨⟨9876928866344041,[4, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22588344723319977,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨39592320448263917,[8, 0, 2, 6, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩]
def t7095 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c7311 : Cut := ⟨7311,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7311 : AnnotatedLeaf := [⟨⟨44550672453131232,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15951474259849101,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11555447324947601,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7311 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c7349 : Cut := ⟨7349,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f7349 : AnnotatedLeaf := [⟨⟨3219582877239318,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14228821317530845,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨54609189843157772,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t7349 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c7419 : Cut := ⟨7419,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f7419 : AnnotatedLeaf := [⟨⟨7834060550974923,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12589352166173131,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨51634181320779881,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7419 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c7423 : Cut := ⟨7423,[(16506554754733027,18864634005409174),(424454265121706416,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f7423 : AnnotatedLeaf := [⟨⟨10802881199522401,[4, 0, 2, 1, 11]⟩,.terminal⟩,⟨⟨60250365806081580,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1004347032323953,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩]
def t7423 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c7426 : Cut := ⟨7426,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f7426 : AnnotatedLeaf := [⟨⟨16870742874021731,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30476212738957036,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨24710638424949168,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t7426 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c7495 : Cut := ⟨7495,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8684093723650863),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7495 : AnnotatedLeaf := [⟨⟨8521270870953286,[4, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3237722511847238,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨60298600655127411,[8, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t7495 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done .done) .done)
def cuts : List Cut := [c7088,c7095,c7311,c7349,c7419,c7423,c7426,c7495]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7088,t7088,c7088.box),(f7095,t7095,c7095.box),(f7311,t7311,c7311.box),(f7349,t7349,c7349.box),(f7419,t7419,c7419.box),(f7423,t7423,c7423.box),(f7426,t7426,c7426.box),(f7495,t7495,c7495.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7088 : FifthStrict.CornerKernel.rawCheck f7088 t7088 c7088.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7088 : StrictCut c7088 := physical c7088 f7088 t7088 check7088
theorem check7095 : FifthStrict.CornerKernel.rawCheck f7095 t7095 c7095.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7095 : StrictCut c7095 := physical c7095 f7095 t7095 check7095
theorem check7311 : FifthStrict.CornerKernel.rawCheck f7311 t7311 c7311.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7311 : StrictCut c7311 := physical c7311 f7311 t7311 check7311
theorem check7349 : FifthStrict.CornerKernel.rawCheck f7349 t7349 c7349.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7349 : StrictCut c7349 := physical c7349 f7349 t7349 check7349
theorem check7419 : FifthStrict.CornerKernel.rawCheck f7419 t7419 c7419.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7419 : StrictCut c7419 := physical c7419 f7419 t7419 check7419
theorem check7423 : FifthStrict.CornerKernel.rawCheck f7423 t7423 c7423.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7423 : StrictCut c7423 := physical c7423 f7423 t7423 check7423
theorem check7426 : FifthStrict.CornerKernel.rawCheck f7426 t7426 c7426.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7426 : StrictCut c7426 := physical c7426 f7426 t7426 check7426
theorem check7495 : FifthStrict.CornerKernel.rawCheck f7495 t7495 c7495.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7495 : StrictCut c7495 := physical c7495 f7495 t7495 check7495
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7088
  · exact area7095
  · exact area7311
  · exact area7349
  · exact area7419
  · exact area7423
  · exact area7426
  · exact area7495
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0262
