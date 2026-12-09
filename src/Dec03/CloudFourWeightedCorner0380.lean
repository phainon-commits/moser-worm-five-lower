import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0380
def c12774 : Cut := ⟨12774,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12774 : AnnotatedLeaf := [⟨⟨548435680484628,[6, 2, 10, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7864707942755947,[9, 6, 2, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8371155735252268,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13071120520941838,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42202174158493253,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12774 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c12912 : Cut := ⟨12912,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12912 : AnnotatedLeaf := [⟨⟨30065549551424475,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2908178490614632,[6, 2, 7, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨9554265264478147,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨11360294319475433,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18169306411935246,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12912 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c13142 : Cut := ⟨13142,[(67794778456939221,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f13142 : AnnotatedLeaf := [⟨⟨3923584490125963,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2952898586396075,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨17754387112134623,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨12168799259555434,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35257924589715838,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t13142 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c13346 : Cut := ⟨13346,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13346 : AnnotatedLeaf := [⟨⟨21092667704751379,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10233685283616196,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨21211787914776208,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨982652363273926,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18536800771510224,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t13346 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c13361 : Cut := ⟨13361,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,7074237752028440),(-3059658892542689,-2719696793371279),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f13361 : AnnotatedLeaf := [⟨⟨7211278158016248,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25806284424991139,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12547940030909127,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8782486719767477,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17709604704243942,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t13361 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c15238 : Cut := ⟨15238,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-7576200288982378,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15238 : AnnotatedLeaf := [⟨⟨9377301325123409,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨9743946432431857,[0, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3825682070892046,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15190895762312448,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨33919768447168174,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t15238 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c15239 : Cut := ⟨15239,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-6906294528154629,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15239 : AnnotatedLeaf := [⟨⟨9377301325123409,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨9743946432431857,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3825682070892046,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15190895762312448,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨33919768447168174,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t15239 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c15452 : Cut := ⟨15452,[(9432317002704587,11790396253380733),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(11839963420357033,12916323731298582),(-21757574346970227,-13598483966856393),(10763603109415485,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f15452 : AnnotatedLeaf := [⟨⟨36848104796694030,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17554312051032194,[2, 6, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8550379248090468,[2, 10, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1972769965340311,[9, 0, 6, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7132027976770930,[4, 12, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t15452 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c12774,c12912,c13142,c13346,c13361,c15238,c15239,c15452]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12774,t12774,c12774.box),(f12912,t12912,c12912.box),(f13142,t13142,c13142.box),(f13346,t13346,c13346.box),(f13361,t13361,c13361.box),(f15238,t15238,c15238.box),(f15239,t15239,c15239.box),(f15452,t15452,c15452.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12774 : FifthStrict.CornerKernel.rawCheck f12774 t12774 c12774.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12774 : StrictCut c12774 := physical c12774 f12774 t12774 check12774
theorem check12912 : FifthStrict.CornerKernel.rawCheck f12912 t12912 c12912.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12912 : StrictCut c12912 := physical c12912 f12912 t12912 check12912
theorem check13142 : FifthStrict.CornerKernel.rawCheck f13142 t13142 c13142.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13142 : StrictCut c13142 := physical c13142 f13142 t13142 check13142
theorem check13346 : FifthStrict.CornerKernel.rawCheck f13346 t13346 c13346.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13346 : StrictCut c13346 := physical c13346 f13346 t13346 check13346
theorem check13361 : FifthStrict.CornerKernel.rawCheck f13361 t13361 c13361.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13361 : StrictCut c13361 := physical c13361 f13361 t13361 check13361
theorem check15238 : FifthStrict.CornerKernel.rawCheck f15238 t15238 c15238.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15238 : StrictCut c15238 := physical c15238 f15238 t15238 check15238
theorem check15239 : FifthStrict.CornerKernel.rawCheck f15239 t15239 c15239.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15239 : StrictCut c15239 := physical c15239 f15239 t15239 check15239
theorem check15452 : FifthStrict.CornerKernel.rawCheck f15452 t15452 c15452.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15452 : StrictCut c15452 := physical c15452 f15452 t15452 check15452
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12774
  · exact area12912
  · exact area13142
  · exact area13346
  · exact area13361
  · exact area15238
  · exact area15239
  · exact area15452
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0380
