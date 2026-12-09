import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0150
def c10182 : Cut := ⟨10182,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10182 : AnnotatedLeaf := [⟨⟨25968716339434775,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7331253396359774,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨2084486187612039,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20229876539970909,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16443261574550436,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10182 : CornerProof.Search := (.branch (2,1) .done .done)
def c10470 : Cut := ⟨10470,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f10470 : AnnotatedLeaf := [⟨⟨315393711518801,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13909576934469222,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3235324870698545,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38951544224950327,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15645754296291040,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10470 : CornerProof.Search := (.branch (2,3) .done .done)
def c10482 : Cut := ⟨10482,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f10482 : AnnotatedLeaf := [⟨⟨2908438327390295,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨24589118697045275,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11083058047593406,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20194797441846568,[12, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨13282181524052390,[12, 0, 9, 6, 2, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t10482 : CornerProof.Search := (.branch (0,0) .done .done)
def c10588 : Cut := ⟨10588,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10588 : AnnotatedLeaf := [⟨⟨2694074842313648,[0, 8, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨9394433882797055,[4, 0, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨20350269143110381,[2, 1, 6, 4, 12, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4421298758109700,[8, 5, 10, 1, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨35197517411597151,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10588 : CornerProof.Search := (.branch (1,0) .done .done)
def c10622 : Cut := ⟨10622,[(73100456770960552,74279496396298625),(343100530973379353,344869090411386463),(0,10611356628042660),(10878787173485113,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f10622 : AnnotatedLeaf := [⟨⟨21817946721270993,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10249633440850326,[0, 9, 6, 2, 7, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8750790881210715,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6755214613327036,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24484008381268862,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10622 : CornerProof.Search := (.branch (1,3) .done .done)
def c10677 : Cut := ⟨10677,[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,4079545190056917),(0,4305441243766194)]⟩
def f10677 : AnnotatedLeaf := [⟨⟨7744544987168674,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17470343426311703,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11376827790312247,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14906735343187187,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 9 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨20559142490948122,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10677 : CornerProof.Search := (.branch (1,0) .done .done)
def c10722 : Cut := ⟨10722,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10722 : AnnotatedLeaf := [⟨⟨37583768985594610,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4488287965098188,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2079464637998724,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12119091048884310,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15786981400352101,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10722 : CornerProof.Search := (.branch (1,0) .done .done)
def c10724 : Cut := ⟨10724,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10724 : AnnotatedLeaf := [⟨⟨14163103782961938,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨13413553700192790,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5705895283642507,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19705768584097396,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨19069272687033303,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10724 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c10182,c10470,c10482,c10588,c10622,c10677,c10722,c10724]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10182,t10182,c10182.box),(f10470,t10470,c10470.box),(f10482,t10482,c10482.box),(f10588,t10588,c10588.box),(f10622,t10622,c10622.box),(f10677,t10677,c10677.box),(f10722,t10722,c10722.box),(f10724,t10724,c10724.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10182 : FifthStrict.CornerKernel.rawCheck f10182 t10182 c10182.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10182 : StrictCut c10182 := physical c10182 f10182 t10182 check10182
theorem check10470 : FifthStrict.CornerKernel.rawCheck f10470 t10470 c10470.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10470 : StrictCut c10470 := physical c10470 f10470 t10470 check10470
theorem check10482 : FifthStrict.CornerKernel.rawCheck f10482 t10482 c10482.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10482 : StrictCut c10482 := physical c10482 f10482 t10482 check10482
theorem check10588 : FifthStrict.CornerKernel.rawCheck f10588 t10588 c10588.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10588 : StrictCut c10588 := physical c10588 f10588 t10588 check10588
theorem check10622 : FifthStrict.CornerKernel.rawCheck f10622 t10622 c10622.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10622 : StrictCut c10622 := physical c10622 f10622 t10622 check10622
theorem check10677 : FifthStrict.CornerKernel.rawCheck f10677 t10677 c10677.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10677 : StrictCut c10677 := physical c10677 f10677 t10677 check10677
theorem check10722 : FifthStrict.CornerKernel.rawCheck f10722 t10722 c10722.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10722 : StrictCut c10722 := physical c10722 f10722 t10722 check10722
theorem check10724 : FifthStrict.CornerKernel.rawCheck f10724 t10724 c10724.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10724 : StrictCut c10724 := physical c10724 f10724 t10724 check10724
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10182
  · exact area10470
  · exact area10482
  · exact area10588
  · exact area10622
  · exact area10677
  · exact area10722
  · exact area10724
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0150
