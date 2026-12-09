import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0225
def c6790 : Cut := ⟨6790,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6790 : AnnotatedLeaf := [⟨⟨7148574353049105,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10172738620524632,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨54736281064354197,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,.terminal⟩]
def t6790 : CornerProof.Search := .done
def c6792 : Cut := ⟨6792,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6792 : AnnotatedLeaf := [⟨⟨7148574353049105,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10172738620524632,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨54736281064354197,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6792 : CornerProof.Search := .done
def c6821 : Cut := ⟨6821,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(-8610882487532389,-6458161865649292),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6821 : AnnotatedLeaf := [⟨⟨18905677016639669,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12081905943653819,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41070011077634446,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6821 : CornerProof.Search := .done
def c6840 : Cut := ⟨6840,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6840 : AnnotatedLeaf := [⟨⟨24457844629161661,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨1418589134855808,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨46181160273910465,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6840 : CornerProof.Search := .done
def c6869 : Cut := ⟨6869,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6869 : AnnotatedLeaf := [⟨⟨28386567330145687,[4, 7, 12, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32680870055140687,[4, 7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10990156652641561,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t6869 : CornerProof.Search := .done
def c6870 : Cut := ⟨6870,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6870 : AnnotatedLeaf := [⟨⟨1344490654926435,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14703131509846976,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨56009971873154524,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6870 : CornerProof.Search := .done
def c6871 : Cut := ⟨6871,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f6871 : AnnotatedLeaf := [⟨⟨15427533837881726,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨5093990121407767,[4, 7, 12, 0, 8, 5, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨51536070078638441,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t6871 : CornerProof.Search := .done
def c6873 : Cut := ⟨6873,[(0,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6873 : AnnotatedLeaf := [⟨⟨1344490654926435,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14703131509846976,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨56009971873154524,[4, 7, 12, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6873 : CornerProof.Search := .done
def c6885 : Cut := ⟨6885,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f6885 : AnnotatedLeaf := [⟨⟨14811173282550027,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨41334658156179049,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨15911762599198859,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t6885 : CornerProof.Search := .done
def c6886 : Cut := ⟨6886,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f6886 : AnnotatedLeaf := [⟨⟨14811173282550027,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 7 true) .terminal .terminal))⟩,⟨⟨41334658156179049,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨15911762599198859,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t6886 : CornerProof.Search := .done
def c6887 : Cut := ⟨6887,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6887 : AnnotatedLeaf := [⟨⟨4855794665058547,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨39158154781268545,[0, 9, 8, 5, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨28043644591600842,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t6887 : CornerProof.Search := .done
def c6892 : Cut := ⟨6892,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f6892 : AnnotatedLeaf := [⟨⟨41338923173112559,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨94009795946394,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨30624661068868981,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t6892 : CornerProof.Search := .done
def c6896 : Cut := ⟨6896,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f6896 : AnnotatedLeaf := [⟨⟨41338923173112559,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨94009795946394,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨30624661068868981,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t6896 : CornerProof.Search := .done
def c6911 : Cut := ⟨6911,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6911 : AnnotatedLeaf := [⟨⟨14253919698110195,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25586029554368822,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32217644785448917,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6911 : CornerProof.Search := .done
def c6916 : Cut := ⟨6916,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6916 : AnnotatedLeaf := [⟨⟨10431429778634030,[0, 9, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨43883104961230014,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17743059298063891,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t6916 : CornerProof.Search := .done
def c6950 : Cut := ⟨6950,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6950 : AnnotatedLeaf := [⟨⟨25064027265508285,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2117488709796598,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44876078062623052,[0, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6950 : CornerProof.Search := .done
def c6987 : Cut := ⟨6987,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6987 : AnnotatedLeaf := [⟨⟨353625164756922,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46157341420028446,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25546627453142566,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6987 : CornerProof.Search := .done
def c6993 : Cut := ⟨6993,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f6993 : AnnotatedLeaf := [⟨⟨18153379810155419,[6, 2, 7, 10, 1, 8, 4, 9]⟩,.terminal⟩,⟨⟨8700678139206662,[9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨45203536088565853,[9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6993 : CornerProof.Search := .done
def cuts : List Cut := [c6790,c6792,c6821,c6840,c6869,c6870,c6871,c6873,c6885,c6886,c6887,c6892,c6896,c6911,c6916,c6950,c6987,c6993]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6790,t6790,c6790.box),(f6792,t6792,c6792.box),(f6821,t6821,c6821.box),(f6840,t6840,c6840.box),(f6869,t6869,c6869.box),(f6870,t6870,c6870.box),(f6871,t6871,c6871.box),(f6873,t6873,c6873.box),(f6885,t6885,c6885.box),(f6886,t6886,c6886.box),(f6887,t6887,c6887.box),(f6892,t6892,c6892.box),(f6896,t6896,c6896.box),(f6911,t6911,c6911.box),(f6916,t6916,c6916.box),(f6950,t6950,c6950.box),(f6987,t6987,c6987.box),(f6993,t6993,c6993.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6790 : FifthStrict.CornerKernel.rawCheck f6790 t6790 c6790.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6790 : StrictCut c6790 := physical c6790 f6790 t6790 check6790
theorem check6792 : FifthStrict.CornerKernel.rawCheck f6792 t6792 c6792.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6792 : StrictCut c6792 := physical c6792 f6792 t6792 check6792
theorem check6821 : FifthStrict.CornerKernel.rawCheck f6821 t6821 c6821.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6821 : StrictCut c6821 := physical c6821 f6821 t6821 check6821
theorem check6840 : FifthStrict.CornerKernel.rawCheck f6840 t6840 c6840.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6840 : StrictCut c6840 := physical c6840 f6840 t6840 check6840
theorem check6869 : FifthStrict.CornerKernel.rawCheck f6869 t6869 c6869.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6869 : StrictCut c6869 := physical c6869 f6869 t6869 check6869
theorem check6870 : FifthStrict.CornerKernel.rawCheck f6870 t6870 c6870.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6870 : StrictCut c6870 := physical c6870 f6870 t6870 check6870
theorem check6871 : FifthStrict.CornerKernel.rawCheck f6871 t6871 c6871.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6871 : StrictCut c6871 := physical c6871 f6871 t6871 check6871
theorem check6873 : FifthStrict.CornerKernel.rawCheck f6873 t6873 c6873.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6873 : StrictCut c6873 := physical c6873 f6873 t6873 check6873
theorem check6885 : FifthStrict.CornerKernel.rawCheck f6885 t6885 c6885.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6885 : StrictCut c6885 := physical c6885 f6885 t6885 check6885
theorem check6886 : FifthStrict.CornerKernel.rawCheck f6886 t6886 c6886.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6886 : StrictCut c6886 := physical c6886 f6886 t6886 check6886
theorem check6887 : FifthStrict.CornerKernel.rawCheck f6887 t6887 c6887.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6887 : StrictCut c6887 := physical c6887 f6887 t6887 check6887
theorem check6892 : FifthStrict.CornerKernel.rawCheck f6892 t6892 c6892.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6892 : StrictCut c6892 := physical c6892 f6892 t6892 check6892
theorem check6896 : FifthStrict.CornerKernel.rawCheck f6896 t6896 c6896.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6896 : StrictCut c6896 := physical c6896 f6896 t6896 check6896
theorem check6911 : FifthStrict.CornerKernel.rawCheck f6911 t6911 c6911.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6911 : StrictCut c6911 := physical c6911 f6911 t6911 check6911
theorem check6916 : FifthStrict.CornerKernel.rawCheck f6916 t6916 c6916.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6916 : StrictCut c6916 := physical c6916 f6916 t6916 check6916
theorem check6950 : FifthStrict.CornerKernel.rawCheck f6950 t6950 c6950.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6950 : StrictCut c6950 := physical c6950 f6950 t6950 check6950
theorem check6987 : FifthStrict.CornerKernel.rawCheck f6987 t6987 c6987.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6987 : StrictCut c6987 := physical c6987 f6987 t6987 check6987
theorem check6993 : FifthStrict.CornerKernel.rawCheck f6993 t6993 c6993.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6993 : StrictCut c6993 := physical c6993 f6993 t6993 check6993
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6790
  · exact area6792
  · exact area6821
  · exact area6840
  · exact area6869
  · exact area6870
  · exact area6871
  · exact area6873
  · exact area6885
  · exact area6886
  · exact area6887
  · exact area6892
  · exact area6896
  · exact area6911
  · exact area6916
  · exact area6950
  · exact area6987
  · exact area6993
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0225
