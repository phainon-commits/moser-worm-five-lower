import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0193
def c269 : Cut := ⟨269,[(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-16789433101780077,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f269 : AnnotatedLeaf := [⟨⟨38672195136072448,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11817006283538176,[9, 5, 10, 1, 11, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11738400576473856,[1, 11, 7, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1822796934167296,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨233112443802624,[2, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774082663873536,[0, 5, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t269 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)) .done)
def c351 : Cut := ⟨351,[(59541501079572706,60131020892241743),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f351 : AnnotatedLeaf := [⟨⟨24756910412432384,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23735951574927616,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨12597057782238464,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6976359617764864,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨2064605274885888,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1926709375678720,[4, 0, 9, 5, 10, 1]⟩,.terminal⟩]
def t351 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))))
def c722 : Cut := ⟨722,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8080068779900112,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f722 : AnnotatedLeaf := [⟨⟨24122998139871744,[11, 6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18142412007964928,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15487507899213056,[12, 0, 9, 7, 2, 8, 10, 1, 3, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6059775856530176,[3, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4241841719816448,[0, 9, 8, 3, 6]⟩,.terminal⟩,⟨⟨4003058414531584,[3, 6, 12, 0, 9, 7, 2, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t722 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done) .done)
def c747 : Cut := ⟨747,[(63668139768255964,66026219018932111),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f747 : AnnotatedLeaf := [⟨⟨26419155081055232,[6, 12, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23577387419403264,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7341503019687936,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6518362397456896,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4460945800186368,[1, 3, 11, 6, 12, 0, 9, 7, 8]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3740240320138240,[11, 6, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t747 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (2,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done) .done))
def c883 : Cut := ⟨883,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3316048946263331,3426583911138775),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f883 : AnnotatedLeaf := [⟨⟨27153412281679360,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨2699523711391744,[12, 0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨10114308696045312,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨14418886643785728,[12, 0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨10895852046450432,[0, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨6775610658575360,[0, 2, 7, 1, 4, 12]⟩,.terminal⟩]
def t883 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)))
def c894 : Cut := ⟨894,[(60425780798576261,60720540704910780),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]⟩
def f894 : AnnotatedLeaf := [⟨⟨20350714205278720,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14546440297965824,[10, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14281981272052480,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11252728217971968,[1, 5, 12, 0, 9, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9633941021566208,[12, 0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1991789023092736,[10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t894 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)) .done)
def c909 : Cut := ⟨909,[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2421810699618486,-2152720621883098),(-10198862975142295,-9518938776799475),(-3229080932824647,-2152720621883098),(-3059658892542689,-2719696793371279),(-538180155470775,0)]⟩
def f909 : AnnotatedLeaf := [⟨⟨21790732628675840,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14669281535824896,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11368293714923264,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨9751962656200448,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨8378388780261888,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨6098934722041600,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t909 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) .done .done)))))
def c978 : Cut := ⟨978,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3094979016512442,3316048946263331),(-8159090380113836,-7479166181771017),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(0,1076360310941548)]⟩
def f978 : AnnotatedLeaf := [⟨⟨29516814550809344,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17717898577690368,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14451247523388416,[6, 2, 1, 3, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7465899430002176,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1586259747997696,[1, 5, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1319474208039936,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t978 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)))
def cuts : List Cut := [c269,c351,c722,c747,c883,c894,c909,c978]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f269,t269,c269.box),(f351,t351,c351.box),(f722,t722,c722.box),(f747,t747,c747.box),(f883,t883,c883.box),(f894,t894,c894.box),(f909,t909,c909.box),(f978,t978,c978.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check269 : FifthStrict.CornerKernel.rawCheck f269 t269 c269.box = true := check_of_batch batchCheckOK 0 rfl
theorem area269 : StrictCut c269 := physical c269 f269 t269 check269
theorem check351 : FifthStrict.CornerKernel.rawCheck f351 t351 c351.box = true := check_of_batch batchCheckOK 1 rfl
theorem area351 : StrictCut c351 := physical c351 f351 t351 check351
theorem check722 : FifthStrict.CornerKernel.rawCheck f722 t722 c722.box = true := check_of_batch batchCheckOK 2 rfl
theorem area722 : StrictCut c722 := physical c722 f722 t722 check722
theorem check747 : FifthStrict.CornerKernel.rawCheck f747 t747 c747.box = true := check_of_batch batchCheckOK 3 rfl
theorem area747 : StrictCut c747 := physical c747 f747 t747 check747
theorem check883 : FifthStrict.CornerKernel.rawCheck f883 t883 c883.box = true := check_of_batch batchCheckOK 4 rfl
theorem area883 : StrictCut c883 := physical c883 f883 t883 check883
theorem check894 : FifthStrict.CornerKernel.rawCheck f894 t894 c894.box = true := check_of_batch batchCheckOK 5 rfl
theorem area894 : StrictCut c894 := physical c894 f894 t894 check894
theorem check909 : FifthStrict.CornerKernel.rawCheck f909 t909 c909.box = true := check_of_batch batchCheckOK 6 rfl
theorem area909 : StrictCut c909 := physical c909 f909 t909 check909
theorem check978 : FifthStrict.CornerKernel.rawCheck f978 t978 c978.box = true := check_of_batch batchCheckOK 7 rfl
theorem area978 : StrictCut c978 := physical c978 f978 t978 check978
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area269
  · exact area351
  · exact area722
  · exact area747
  · exact area883
  · exact area894
  · exact area909
  · exact area978
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0193
