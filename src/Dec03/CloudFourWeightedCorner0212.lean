import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0212
def c31798 : Cut := ⟨31798,[(66026219018932111,70742377520284405),(339563412097365133,360786125353450453),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8392274879316063,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def f31798 : AnnotatedLeaf := [⟨⟨22418386727660764,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2913566308978442,[2, 7, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2354074615667792,[4, 0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8593361035023719,[2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23577802206757498,[2, 7, 10, 11, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12200403143839717,[2, 10, 1, 5, 0, 6]⟩,(.rotate 1 .terminal)⟩]
def t31798 : CornerProof.Search := (.branch (1,3) .done .done)
def c32018 : Cut := ⟨32018,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(5305678314021330,7074237752028440),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f32018 : AnnotatedLeaf := [⟨⟨2655583404960843,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25752043765848744,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5453976098220794,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5343614272459372,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22270873807853238,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10581502688584941,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t32018 : CornerProof.Search := (.branch (1,3) .done .done)
def c32861 : Cut := ⟨32861,[(61310060517579817,63668139768255964),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f32861 : AnnotatedLeaf := [⟨⟨441743243584400,[5, 0, 9, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨7708110650010465,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14448459925802665,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨673958135801253,[2, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31621610020070655,[2, 7, 10, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17163712062658496,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32861 : CornerProof.Search := (.branch (2,3) .done .done)
def c33196 : Cut := ⟨33196,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33196 : AnnotatedLeaf := [⟨⟨5997730412993560,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6166607328569421,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18323304371090998,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13337524147456303,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8297886132482622,[0, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19934541645335028,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t33196 : CornerProof.Search := (.branch (0,3) .done .done)
def c33270 : Cut := ⟨33270,[(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33270 : AnnotatedLeaf := [⟨⟨4738002692545499,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18745594081897791,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨972732555573347,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18494872926034552,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26928243548267138,[2, 7, 10, 1, 3, 4, 5, 12, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2178148233609607,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33270 : CornerProof.Search := (.branch (1,0) .done .done)
def c33938 : Cut := ⟨33938,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33938 : AnnotatedLeaf := [⟨⟨12109464670833466,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7298214708561222,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16499058812532012,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19830921043499558,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8052554748590788,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8267380053910887,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33938 : CornerProof.Search := (.branch (1,3) .done .done)
def c34348 : Cut := ⟨34348,[(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,4843621399236968),(-5439393586742557,0),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34348 : AnnotatedLeaf := [⟨⟨1277789819807006,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5765149390376250,[0, 2, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27425963409317246,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5775703449991649,[0, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23462458367539429,[8, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨8350529600896352,[9, 2, 1, 4, 7]⟩,.terminal⟩]
def t34348 : CornerProof.Search := (.branch (0,0) .done .done)
def c2761 : Cut := ⟨2761,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f2761 : AnnotatedLeaf := [⟨⟨859933236718471,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2584937128374805,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨14236669672321598,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨9300099674262202,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5139513726280813,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27921191905984228,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12015248693985815,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2761 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c31798,c32018,c32861,c33196,c33270,c33938,c34348,c2761]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31798,t31798,c31798.box),(f32018,t32018,c32018.box),(f32861,t32861,c32861.box),(f33196,t33196,c33196.box),(f33270,t33270,c33270.box),(f33938,t33938,c33938.box),(f34348,t34348,c34348.box),(f2761,t2761,c2761.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31798 : FifthStrict.CornerKernel.rawCheck f31798 t31798 c31798.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31798 : StrictCut c31798 := physical c31798 f31798 t31798 check31798
theorem check32018 : FifthStrict.CornerKernel.rawCheck f32018 t32018 c32018.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32018 : StrictCut c32018 := physical c32018 f32018 t32018 check32018
theorem check32861 : FifthStrict.CornerKernel.rawCheck f32861 t32861 c32861.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32861 : StrictCut c32861 := physical c32861 f32861 t32861 check32861
theorem check33196 : FifthStrict.CornerKernel.rawCheck f33196 t33196 c33196.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33196 : StrictCut c33196 := physical c33196 f33196 t33196 check33196
theorem check33270 : FifthStrict.CornerKernel.rawCheck f33270 t33270 c33270.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33270 : StrictCut c33270 := physical c33270 f33270 t33270 check33270
theorem check33938 : FifthStrict.CornerKernel.rawCheck f33938 t33938 c33938.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33938 : StrictCut c33938 := physical c33938 f33938 t33938 check33938
theorem check34348 : FifthStrict.CornerKernel.rawCheck f34348 t34348 c34348.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34348 : StrictCut c34348 := physical c34348 f34348 t34348 check34348
theorem check2761 : FifthStrict.CornerKernel.rawCheck f2761 t2761 c2761.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2761 : StrictCut c2761 := physical c2761 f2761 t2761 check2761
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31798
  · exact area32018
  · exact area32861
  · exact area33196
  · exact area33270
  · exact area33938
  · exact area34348
  · exact area2761
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0212
