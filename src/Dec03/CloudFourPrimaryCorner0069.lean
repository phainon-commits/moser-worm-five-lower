import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0069
def c22141 : Cut := ⟨22141,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f22141 : AnnotatedLeaf := [⟨⟨18994650408463872,[4, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11275165916611584,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17580674839341056,[9, 2, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22627113639317248,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1579989234194176,[9, 2, 5, 10, 3, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t22141 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c23179 : Cut := ⟨23179,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f23179 : AnnotatedLeaf := [⟨⟨25736528823104768,[0, 9, 6, 2, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19318438337664256,[10, 1, 3, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15124262905890048,[10, 1, 11, 5, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10491129027258368,[10, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1387234944010496,[3, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩]
def t23179 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c35837 : Cut := ⟨35837,[(62489100142917890,63668139768255964),(87543692181351948,88427971900355503),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(5439393586742556,5779355685913965),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def f35837 : AnnotatedLeaf := [⟨⟨18994650408463872,[4, 12, 0, 9, 8, 2, 5, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11275165916611584,[7, 12, 0, 9, 8, 2, 5, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17580674839341056,[9, 2, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22627113639317248,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1579989234194176,[9, 2, 5, 10, 3, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t35837 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c2007 : Cut := ⟨2007,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4197892402360826,-2570585492012802)]⟩
def f2007 : AnnotatedLeaf := [⟨⟨21047387906926336,[7, 1, 5, 4, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19245466799050496,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5465118999616512,[7, 1, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9364995381368576,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14954610895361792,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1980014055604224,[1, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t2007 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c2246 : Cut := ⟨2246,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,-925626632853308)]⟩
def f2246 : AnnotatedLeaf := [⟨⟨24704420307564800,[12, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17225202070500608,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1988575193107200,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10855820943957248,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17008283442432000,[2, 7, 10, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨275292080366080,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t2246 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c774 : Cut := ⟨774,[(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(204405777007390,2152720621883097)]⟩
def f774 : AnnotatedLeaf := [⟨⟨14022729958598912,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨27157086684160000,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 3 9 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1867057849544192,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨5976211880353792,[8, 5, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6859293087464448,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13431696015192576,[6, 4, 7, 0, 9, 8, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2743518562614016,[1, 11, 6, 4, 7, 0, 8, 10]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩]
def t774 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c1107 : Cut := ⟨1107,[(61310060517579817,62489100142917890),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(0,679924198342819),(-2825445816221567,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3300215469082947),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f1107 : AnnotatedLeaf := [⟨⟨11692282421576960,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.rotate 2 .terminal)⟩,⟨⟨5484673664311808,[12, 0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7642832434470656,[12, 0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8848350830387456,[12, 0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8733057558582272,[3, 4, 12, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨3575539810717952,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨26080857317880832,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩]
def t1107 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) .done)
def c14600 : Cut := ⟨14600,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]⟩
def f14600 : AnnotatedLeaf := [⟨⟨21706632377776128,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20756302886206208,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13689944586943744,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7418190715984640,[12, 0, 9, 2, 10, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2954541532135680,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2879920220870400,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2652061718011136,[0, 7, 3, 5, 12]⟩,.terminal⟩]
def t14600 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c22141,c23179,c35837,c2007,c2246,c774,c1107,c14600]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f22141,t22141,c22141.box),(f23179,t23179,c23179.box),(f35837,t35837,c35837.box),(f2007,t2007,c2007.box),(f2246,t2246,c2246.box),(f774,t774,c774.box),(f1107,t1107,c1107.box),(f14600,t14600,c14600.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check22141 : FifthStrict.CornerKernel.rawCheck f22141 t22141 c22141.box = true := check_of_batch batchCheckOK 0 rfl
theorem area22141 : StrictCut c22141 := physical c22141 f22141 t22141 check22141
theorem check23179 : FifthStrict.CornerKernel.rawCheck f23179 t23179 c23179.box = true := check_of_batch batchCheckOK 1 rfl
theorem area23179 : StrictCut c23179 := physical c23179 f23179 t23179 check23179
theorem check35837 : FifthStrict.CornerKernel.rawCheck f35837 t35837 c35837.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35837 : StrictCut c35837 := physical c35837 f35837 t35837 check35837
theorem check2007 : FifthStrict.CornerKernel.rawCheck f2007 t2007 c2007.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2007 : StrictCut c2007 := physical c2007 f2007 t2007 check2007
theorem check2246 : FifthStrict.CornerKernel.rawCheck f2246 t2246 c2246.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2246 : StrictCut c2246 := physical c2246 f2246 t2246 check2246
theorem check774 : FifthStrict.CornerKernel.rawCheck f774 t774 c774.box = true := check_of_batch batchCheckOK 5 rfl
theorem area774 : StrictCut c774 := physical c774 f774 t774 check774
theorem check1107 : FifthStrict.CornerKernel.rawCheck f1107 t1107 c1107.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1107 : StrictCut c1107 := physical c1107 f1107 t1107 check1107
theorem check14600 : FifthStrict.CornerKernel.rawCheck f14600 t14600 c14600.box = true := check_of_batch batchCheckOK 7 rfl
theorem area14600 : StrictCut c14600 := physical c14600 f14600 t14600 check14600
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area22141
  · exact area23179
  · exact area35837
  · exact area2007
  · exact area2246
  · exact area774
  · exact area1107
  · exact area14600
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0069
