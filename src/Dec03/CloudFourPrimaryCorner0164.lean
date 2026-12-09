import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0164
def c254 : Cut := ⟨254,[(61310060517579817,66026219018932111),(31834069884127981,33602629322135091),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-10437802624308339,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-11090720086765705),(-3399620991714099,-2719696793371279),(-2152720621883098,-468077483959095)]⟩
def f254 : AnnotatedLeaf := [⟨⟨28148153930455808,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40041222501134336,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨83771717464832,[8, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨1068258823517184,[5, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨2716187065355776,[8, 5, 1, 7, 12]⟩,.terminal⟩]
def t254 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done))
def c566 : Cut := ⟨566,[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f566 : AnnotatedLeaf := [⟨⟨34727638057809408,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18236193292365312,[7, 0, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13561903714658816,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3174638602893824,[6, 4, 7, 0, 2, 8, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2357220370200576,[7, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩]
def t566 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)
def c645 : Cut := ⟨645,[(9432317002704587,14148475504056880),(138389776024056361,138831915883558139),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4843621399236968),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f645 : AnnotatedLeaf := [⟨⟨39884805792046336,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨14246463011133696,[0, 8, 2, 3, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2675350415868672,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨7877053392845056,[0, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7373921426034176,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t645 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done) .done)
def c887 : Cut := ⟨887,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1345450388676937),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2379734694199870,-2039772595028460),(-538180155470775,0)]⟩
def f887 : AnnotatedLeaf := [⟨⟨21494228838327808,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18964954708220416,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15667713367579392,[6, 2, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8716331331908096,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7214365791892224,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t887 : CornerProof.Search := (.branch (0,3) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)
def c898 : Cut := ⟨898,[(60720540704910780,61015300611245298),(336026293221350912,337794852659358022),(3537118876014220,4421398595017775),(-8839014578456656,-8499052479285246),(-3767261088295421,-3229080932824647),(-10198862975142295,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2379734694199870),(-538180155470775,0)]⟩
def f898 : AnnotatedLeaf := [⟨⟨24998532988428800,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨22321411323976192,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨16234460984022272,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5543540752229632,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨2959647989271040,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩]
def t898 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)
def c907 : Cut := ⟨907,[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-3229080932824647,-2959990855089260),(-7479166181771017,-6799241983428197),(-3767261088295421,-3229080932824647),(-2549715743785575,-2379734694199870),(-538180155470775,0)]⟩
def f907 : AnnotatedLeaf := [⟨⟨16487649010908928,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨9591099001666560,[4, 12, 0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨25467012871414272,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨16957571577964032,[12, 0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨3554261575974144,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t907 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,1) .done .done) .done)))
def c910 : Cut := ⟨910,[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-3229080932824647,-2690900777353873),(-8839014578456656,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-672725194338469,-538180155470775)]⟩
def f910 : AnnotatedLeaf := [⟨⟨5726506863928064,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨29111620458253824,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17625639920576512,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14775586054089216,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4818240741080320,[1, 5, 12, 0, 9, 6, 2, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t910 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (1,3) .done .done))))
def c927 : Cut := ⟨927,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,5747818173523107),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f927 : AnnotatedLeaf := [⟨⟨31904849466391552,[1, 11, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨14099469735206656,[2, 1, 11, 3, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨2516025431639808,[2, 1, 11, 8, 5, 0, 9]⟩,.terminal⟩,⟨⟨11826967693975040,[9, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11710281710714880,[9, 2, 7, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩]
def t927 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)
def cuts : List Cut := [c254,c566,c645,c887,c898,c907,c910,c927]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f254,t254,c254.box),(f566,t566,c566.box),(f645,t645,c645.box),(f887,t887,c887.box),(f898,t898,c898.box),(f907,t907,c907.box),(f910,t910,c910.box),(f927,t927,c927.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check254 : FifthStrict.CornerKernel.rawCheck f254 t254 c254.box = true := check_of_batch batchCheckOK 0 rfl
theorem area254 : StrictCut c254 := physical c254 f254 t254 check254
theorem check566 : FifthStrict.CornerKernel.rawCheck f566 t566 c566.box = true := check_of_batch batchCheckOK 1 rfl
theorem area566 : StrictCut c566 := physical c566 f566 t566 check566
theorem check645 : FifthStrict.CornerKernel.rawCheck f645 t645 c645.box = true := check_of_batch batchCheckOK 2 rfl
theorem area645 : StrictCut c645 := physical c645 f645 t645 check645
theorem check887 : FifthStrict.CornerKernel.rawCheck f887 t887 c887.box = true := check_of_batch batchCheckOK 3 rfl
theorem area887 : StrictCut c887 := physical c887 f887 t887 check887
theorem check898 : FifthStrict.CornerKernel.rawCheck f898 t898 c898.box = true := check_of_batch batchCheckOK 4 rfl
theorem area898 : StrictCut c898 := physical c898 f898 t898 check898
theorem check907 : FifthStrict.CornerKernel.rawCheck f907 t907 c907.box = true := check_of_batch batchCheckOK 5 rfl
theorem area907 : StrictCut c907 := physical c907 f907 t907 check907
theorem check910 : FifthStrict.CornerKernel.rawCheck f910 t910 c910.box = true := check_of_batch batchCheckOK 6 rfl
theorem area910 : StrictCut c910 := physical c910 f910 t910 check910
theorem check927 : FifthStrict.CornerKernel.rawCheck f927 t927 c927.box = true := check_of_batch batchCheckOK 7 rfl
theorem area927 : StrictCut c927 := physical c927 f927 t927 check927
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area254
  · exact area566
  · exact area645
  · exact area887
  · exact area898
  · exact area907
  · exact area910
  · exact area927
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0164
