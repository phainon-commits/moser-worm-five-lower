import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0207
def c25928 : Cut := ⟨25928,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,14148475504056880),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f25928 : AnnotatedLeaf := [⟨⟨1773556516416875,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1470320434537141,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23706347045798450,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16011008532273613,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16988738930511838,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12107622578390015,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t25928 : CornerProof.Search := (.branch (1,3) .done .done)
def c25955 : Cut := ⟨25955,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-10769385010761089,-5439393586742557),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f25955 : AnnotatedLeaf := [⟨⟨1080766560759373,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨724215641511729,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6053264119854680,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5936294324489605,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25866074476068201,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨32396978915244345,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25955 : CornerProof.Search := (.branch (2,3) .done .done)
def c25959 : Cut := ⟨25959,[(0,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f25959 : AnnotatedLeaf := [⟨⟨20555629250893209,[0, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6711436310299669,[8, 0, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23116764029159967,[9, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7024436412344325,[8, 12, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7324598517262401,[0, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7324729517968362,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t25959 : CornerProof.Search := (.branch (1,0) .done .done)
def c26095 : Cut := ⟨26095,[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26095 : AnnotatedLeaf := [⟨⟨11787855259458882,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨10856784170972849,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3976821289119531,[0, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6814107933452581,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22079955915413055,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16542069469511034,[0, 9, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26095 : CornerProof.Search := (.branch (0,0) .done .done)
def c26568 : Cut := ⟨26568,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f26568 : AnnotatedLeaf := [⟨⟨16775395650718537,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8367774513077407,[4, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12872125273312505,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨5409757240473236,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24825242186692295,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3807299173653953,[4, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t26568 : CornerProof.Search := (.branch (2,1) .done .done)
def c26637 : Cut := ⟨26637,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f26637 : AnnotatedLeaf := [⟨⟨2793068144256773,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨229938520993540,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16801102197417274,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28257885826106731,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12796178802905998,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11179420546247617,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26637 : CornerProof.Search := (.branch (1,3) .done .done)
def c26818 : Cut := ⟨26818,[(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26818 : AnnotatedLeaf := [⟨⟨7210210408586726,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1913053030800735,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4773656650733934,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11234686126856588,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30637901322123381,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16288086498826568,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26818 : CornerProof.Search := (.branch (2,0) .done .done)
def c26819 : Cut := ⟨26819,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,-538180155470775)]⟩
def f26819 : AnnotatedLeaf := [⟨⟨18211675034038774,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8188870982907305,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5120921065597769,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19512300986237474,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7949240499812450,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13074585469334161,[0, 9, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t26819 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c25928,c25955,c25959,c26095,c26568,c26637,c26818,c26819]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25928,t25928,c25928.box),(f25955,t25955,c25955.box),(f25959,t25959,c25959.box),(f26095,t26095,c26095.box),(f26568,t26568,c26568.box),(f26637,t26637,c26637.box),(f26818,t26818,c26818.box),(f26819,t26819,c26819.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25928 : FifthStrict.CornerKernel.rawCheck f25928 t25928 c25928.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25928 : StrictCut c25928 := physical c25928 f25928 t25928 check25928
theorem check25955 : FifthStrict.CornerKernel.rawCheck f25955 t25955 c25955.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25955 : StrictCut c25955 := physical c25955 f25955 t25955 check25955
theorem check25959 : FifthStrict.CornerKernel.rawCheck f25959 t25959 c25959.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25959 : StrictCut c25959 := physical c25959 f25959 t25959 check25959
theorem check26095 : FifthStrict.CornerKernel.rawCheck f26095 t26095 c26095.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26095 : StrictCut c26095 := physical c26095 f26095 t26095 check26095
theorem check26568 : FifthStrict.CornerKernel.rawCheck f26568 t26568 c26568.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26568 : StrictCut c26568 := physical c26568 f26568 t26568 check26568
theorem check26637 : FifthStrict.CornerKernel.rawCheck f26637 t26637 c26637.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26637 : StrictCut c26637 := physical c26637 f26637 t26637 check26637
theorem check26818 : FifthStrict.CornerKernel.rawCheck f26818 t26818 c26818.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26818 : StrictCut c26818 := physical c26818 f26818 t26818 check26818
theorem check26819 : FifthStrict.CornerKernel.rawCheck f26819 t26819 c26819.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26819 : StrictCut c26819 := physical c26819 f26819 t26819 check26819
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25928
  · exact area25955
  · exact area25959
  · exact area26095
  · exact area26568
  · exact area26637
  · exact area26818
  · exact area26819
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0207
