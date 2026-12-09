import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0542
def c21701 : Cut := ⟨21701,[(66026219018932111,75458536021636699),(309497901651244261,311266461089251372),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f21701 : AnnotatedLeaf := [⟨⟨14934932992943703,[9, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12535057921987057,[0, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10452611684862231,[0, 6, 7, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34134991438134944,[0, 6, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t21701 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
def c21762 : Cut := ⟨21762,[(0,9432317002704587),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,21757574346970226),(6458161865649291,12631844673492486),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f21762 : AnnotatedLeaf := [⟨⟨19732841106847763,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5323176571739218,[0, 7, 10, 11, 5, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨23992146462965552,[0, 9, 7, 10, 1, 5, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23009429896375402,[0, 9, 7, 10, 11, 5, 6]⟩,(.rotate 5 .terminal)⟩]
def t21762 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c21770 : Cut := ⟨21770,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-961702987884337),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21770 : AnnotatedLeaf := [⟨⟨18517206654386243,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨14326740079511869,[9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26454890341105665,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12758756962924157,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t21770 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (0,0) .done .done) .done))
def c21773 : Cut := ⟨21773,[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f21773 : AnnotatedLeaf := [⟨⟨26379258815295199,[0, 6, 2, 1, 9, 5, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14150148922567978,[0, 6, 2, 7, 12, 1, 9, 4, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5223156966823612,[0, 2, 12, 1, 5, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26305029333241145,[0, 2, 7, 12, 1, 3, 4, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21773 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)
def c21829 : Cut := ⟨21829,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-17678029156913310,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,0)]⟩
def f21829 : AnnotatedLeaf := [⟨⟨1481606528742532,[4, 0, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨1332707364792005,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨7993759642907121,[0, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨61249520501486275,[6, 2, 7, 10, 1, 11, 8, 4, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21829 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def c21867 : Cut := ⟨21867,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16013327417707349,-13598483966856393),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f21867 : AnnotatedLeaf := [⟨⟨13342415574397202,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨19355169281184483,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6769360966957923,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨32590648215388326,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21867 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c24580 : Cut := ⟨24580,[(71067360526655314,71190887830720333),(343100530973379353,344604553604916212),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f24580 : AnnotatedLeaf := [⟨⟨10874751948218989,[0, 6, 2, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13579089161017924,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28711433372373350,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18892319556317670,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t24580 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))
def c25786 : Cut := ⟨25786,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f25786 : AnnotatedLeaf := [⟨⟨30186095997527218,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12303794550299474,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11157426107409624,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18410277382691619,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t25786 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c21701,c21762,c21770,c21773,c21829,c21867,c24580,c25786]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21701,t21701,c21701.box),(f21762,t21762,c21762.box),(f21770,t21770,c21770.box),(f21773,t21773,c21773.box),(f21829,t21829,c21829.box),(f21867,t21867,c21867.box),(f24580,t24580,c24580.box),(f25786,t25786,c25786.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21701 : FifthStrict.CornerKernel.rawCheck f21701 t21701 c21701.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21701 : StrictCut c21701 := physical c21701 f21701 t21701 check21701
theorem check21762 : FifthStrict.CornerKernel.rawCheck f21762 t21762 c21762.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21762 : StrictCut c21762 := physical c21762 f21762 t21762 check21762
theorem check21770 : FifthStrict.CornerKernel.rawCheck f21770 t21770 c21770.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21770 : StrictCut c21770 := physical c21770 f21770 t21770 check21770
theorem check21773 : FifthStrict.CornerKernel.rawCheck f21773 t21773 c21773.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21773 : StrictCut c21773 := physical c21773 f21773 t21773 check21773
theorem check21829 : FifthStrict.CornerKernel.rawCheck f21829 t21829 c21829.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21829 : StrictCut c21829 := physical c21829 f21829 t21829 check21829
theorem check21867 : FifthStrict.CornerKernel.rawCheck f21867 t21867 c21867.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21867 : StrictCut c21867 := physical c21867 f21867 t21867 check21867
theorem check24580 : FifthStrict.CornerKernel.rawCheck f24580 t24580 c24580.box = true := check_of_batch batchCheckOK 6 rfl
theorem area24580 : StrictCut c24580 := physical c24580 f24580 t24580 check24580
theorem check25786 : FifthStrict.CornerKernel.rawCheck f25786 t25786 c25786.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25786 : StrictCut c25786 := physical c25786 f25786 t25786 check25786
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21701
  · exact area21762
  · exact area21770
  · exact area21773
  · exact area21829
  · exact area21867
  · exact area24580
  · exact area25786
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0542
