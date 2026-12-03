import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0196
def c968 : Cut := ⟨968,[(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(3316048946263331,3537118876014220),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(0,538180155470774)]⟩
def f968 : AnnotatedLeaf := [⟨⟨22669585968871936,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11242498381933312,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10973154433131264,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨11102026033395968,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨4386519272749312,[4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10185491462575104,[12, 0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1498318485271040,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t968 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (2,0) .done .done) .done))))
theorem check968 : FifthStrict.CornerKernel.rawCheck f968 t968 c968.box = true := by decide +kernel
theorem area968 : StrictCut c968 := physical c968 f968 t968 check968
def c971 : Cut := ⟨971,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-972920914124163,0),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f971 : AnnotatedLeaf := [⟨⟨19653395479158528,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨5249901753885184,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨12744716580682496,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5301942434110720,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨17795722962057984,[0, 2, 1, 5, 4]⟩,.terminal⟩,⟨⟨7278540297875456,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨4033374530157568,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩]
def t971 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done))))
theorem check971 : FifthStrict.CornerKernel.rawCheck f971 t971 c971.box = true := by decide +kernel
theorem area971 : StrictCut c971 := physical c971 f971 t971 check971
def c1418 : Cut := ⟨1418,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-8610882487532389,-7534522176590841),(-5609374636328262,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f1418 : AnnotatedLeaf := [⟨⟨19383015468897536,[4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7537752054816512,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8678889722157568,[6, 2, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨15031645168627968,[2, 1, 3, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨4963908844453632,[1, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13344459053992960,[2, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3117923724981760,[5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t1418 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))) .done)
theorem check1418 : FifthStrict.CornerKernel.rawCheck f1418 t1418 c1418.box = true := by decide +kernel
theorem area1418 : StrictCut c1418 := physical c1418 f1418 t1418 check1418
def c1435 : Cut := ⟨1435,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-10878787173485114,-10198862975142295),(-8476337448664696,-8341792409797002),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f1435 : AnnotatedLeaf := [⟨⟨4203649081244416,[6, 2, 7, 1, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17014975874596864,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨10203783931324928,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨3758032609851904,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13152304852508928,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨4650087757409792,[6, 2, 7, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19074759930991104,[6, 2, 7, 1, 3, 8, 5, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1435 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)))
theorem check1435 : FifthStrict.CornerKernel.rawCheck f1435 t1435 c1435.box = true := by decide +kernel
theorem area1435 : StrictCut c1435 := physical c1435 f1435 t1435 check1435
def c2049 : Cut := ⟨2049,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8879972565267777,-8610882487532389),(-13938446066027803,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f2049 : AnnotatedLeaf := [⟨⟨7180150580642816,[11, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1748637684008704,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9449195817175552,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27755093035574016,[9, 6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12490740254889728,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3293471856420352,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10140304809216768,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t2049 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (2,0) .done .done)))) .done)
theorem check2049 : FifthStrict.CornerKernel.rawCheck f2049 t2049 c2049.box = true := by decide +kernel
theorem area2049 : StrictCut c2049 := physical c2049 f2049 t2049 check2049
def c2054 : Cut := ⟨2054,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-8072702332061615),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f2054 : AnnotatedLeaf := [⟨⟨37357539543147264,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15586669164340480,[6, 2, 7, 10, 1, 11, 8, 12, 4, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10290658783521024,[2, 1, 3, 5, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1199660859349504,[6, 2, 7, 1, 11, 8, 12, 4, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨849836581289728,[7, 1, 3, 4, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5920339744872960,[6, 2, 7, 10, 1, 11, 3, 4, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨852889361406976,[6, 2, 7, 1, 8, 5, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2054 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done))
theorem check2054 : FifthStrict.CornerKernel.rawCheck f2054 t2054 c2054.box = true := by decide +kernel
theorem area2054 : StrictCut c2054 := physical c2054 f2054 t2054 check2054
def c2107 : Cut := ⟨2107,[(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10198862975142295,-9518938776799475),(11411612008566988,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]⟩
def f2107 : AnnotatedLeaf := [⟨⟨19388445390427136,[6, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4631599706054144,[6, 1, 11, 8, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2918664028255232,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨9331196368912896,[0, 9, 6, 1, 8]⟩,.terminal⟩,⟨⟨13196186639588608,[6, 1, 7, 8, 12, 0]⟩,.terminal⟩,⟨⟨14533654941038848,[8, 0, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8057846963651072,[4, 0, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t2107 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)) .done)
theorem check2107 : FifthStrict.CornerKernel.rawCheck f2107 t2107 c2107.box = true := by decide +kernel
theorem area2107 : StrictCut c2107 := physical c2107 f2107 t2107 check2107
def c2301 : Cut := ⟨2301,[(66026219018932111,68384298269608258),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f2301 : AnnotatedLeaf := [⟨⟨36264511187636224,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10826319480483328,[6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10150628627450112,[5, 12, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6638532598415872,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5567202088238848,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1418272382968320,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1192127672735232,[6, 2, 10, 1, 4, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t2301 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (1,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done)
theorem check2301 : FifthStrict.CornerKernel.rawCheck f2301 t2301 c2301.box = true := by decide +kernel
theorem area2301 : StrictCut c2301 := physical c2301 f2301 t2301 check2301
def cuts : List Cut := [c968,c971,c1418,c1435,c2049,c2054,c2107,c2301]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area968
  · exact area971
  · exact area1418
  · exact area1435
  · exact area2049
  · exact area2054
  · exact area2107
  · exact area2301
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0196
