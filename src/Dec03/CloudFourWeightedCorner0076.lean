import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0076
def c31513 : Cut := ⟨31513,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31513 : AnnotatedLeaf := [⟨⟨15132936020375259,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17814393289742490,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨39110264727810186,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31513 : CornerProof.Search := (.branch (1,3) .done .done)
def c31541 : Cut := ⟨31541,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f31541 : AnnotatedLeaf := [⟨⟨46609990555022883,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14055669599244353,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11391933883660698,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31541 : CornerProof.Search := (.branch (1,3) .done .done)
def c31545 : Cut := ⟨31545,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f31545 : AnnotatedLeaf := [⟨⟨19614216816798823,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25558977908587885,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26884399312541226,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31545 : CornerProof.Search := (.branch (1,0) .done .done)
def c31595 : Cut := ⟨31595,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-10225422953944712,-9687242798473938),(-18357953355256130,-18017991256084720),(-11839963420357035,-11301783264886261),(-4759469388399738,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f31595 : AnnotatedLeaf := [⟨⟨55404528203482381,[4, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2920278978266233,[4, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13732786856179320,[4, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31595 : CornerProof.Search := (.branch (2,1) .done .done)
def c31667 : Cut := ⟨31667,[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31667 : AnnotatedLeaf := [⟨⟨2582556780398293,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨28784299524673978,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40690737732855663,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31667 : CornerProof.Search := (.branch (2,1) .done .done)
def c31745 : Cut := ⟨31745,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f31745 : AnnotatedLeaf := [⟨⟨7819951457889515,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18562105975921265,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45675536604117155,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31745 : CornerProof.Search := (.branch (2,1) .done .done)
def c31790 : Cut := ⟨31790,[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f31790 : AnnotatedLeaf := [⟨⟨26471649044850388,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14753720336425,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45571191272741122,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31790 : CornerProof.Search := (.branch (2,1) .done .done)
def c31880 : Cut := ⟨31880,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31880 : AnnotatedLeaf := [⟨⟨15402089781621686,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨17781581342112579,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38873922914193669,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31880 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c31513,c31541,c31545,c31595,c31667,c31745,c31790,c31880]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31513,t31513,c31513.box),(f31541,t31541,c31541.box),(f31545,t31545,c31545.box),(f31595,t31595,c31595.box),(f31667,t31667,c31667.box),(f31745,t31745,c31745.box),(f31790,t31790,c31790.box),(f31880,t31880,c31880.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31513 : FifthStrict.CornerKernel.rawCheck f31513 t31513 c31513.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31513 : StrictCut c31513 := physical c31513 f31513 t31513 check31513
theorem check31541 : FifthStrict.CornerKernel.rawCheck f31541 t31541 c31541.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31541 : StrictCut c31541 := physical c31541 f31541 t31541 check31541
theorem check31545 : FifthStrict.CornerKernel.rawCheck f31545 t31545 c31545.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31545 : StrictCut c31545 := physical c31545 f31545 t31545 check31545
theorem check31595 : FifthStrict.CornerKernel.rawCheck f31595 t31595 c31595.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31595 : StrictCut c31595 := physical c31595 f31595 t31595 check31595
theorem check31667 : FifthStrict.CornerKernel.rawCheck f31667 t31667 c31667.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31667 : StrictCut c31667 := physical c31667 f31667 t31667 check31667
theorem check31745 : FifthStrict.CornerKernel.rawCheck f31745 t31745 c31745.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31745 : StrictCut c31745 := physical c31745 f31745 t31745 check31745
theorem check31790 : FifthStrict.CornerKernel.rawCheck f31790 t31790 c31790.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31790 : StrictCut c31790 := physical c31790 f31790 t31790 check31790
theorem check31880 : FifthStrict.CornerKernel.rawCheck f31880 t31880 c31880.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31880 : StrictCut c31880 := physical c31880 f31880 t31880 check31880
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31513
  · exact area31541
  · exact area31545
  · exact area31595
  · exact area31667
  · exact area31745
  · exact area31790
  · exact area31880
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0076
