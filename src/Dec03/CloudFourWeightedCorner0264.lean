import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0264
def c8255 : Cut := ⟨8255,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8255 : AnnotatedLeaf := [⟨⟨18478507925852598,[0, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51418169371215990,[8, 1, 11, 4, 7, 0]⟩,.terminal⟩,⟨⟨2160916740859347,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t8255 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c8259 : Cut := ⟨8259,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8259 : AnnotatedLeaf := [⟨⟨1981362549153090,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38098172911319614,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31978058577455230,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t8259 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done .done) .done)
def c8764 : Cut := ⟨8764,[(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-3094535893956954),(-4759469388399738,-4079545190056918),(-4305441243766195,-3297253901967988),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f8764 : AnnotatedLeaf := [⟨⟨39330670028882570,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21458338470365913,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11268585538679451,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8764 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c8788 : Cut := ⟨8788,[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8788 : AnnotatedLeaf := [⟨⟨38550433715289212,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3349652599085301,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨30157507723553422,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t8788 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done .done) .done)
def c8791 : Cut := ⟨8791,[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8791 : AnnotatedLeaf := [⟨⟨38550433715289212,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3349652599085301,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨30157507723553422,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t8791 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done .done) .done)
def c8912 : Cut := ⟨8912,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8912 : AnnotatedLeaf := [⟨⟨3922038926791444,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨38723586960840848,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨29411968150295643,[0, 6, 2, 10, 1, 11, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩]
def t8912 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c9066 : Cut := ⟨9066,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9066 : AnnotatedLeaf := [⟨⟨39476963766779604,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22213202202021404,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10367428069126926,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9066 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c9098 : Cut := ⟨9098,[(0,2358079250676146),(122030601222490594,123799160660497704),(0,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9098 : AnnotatedLeaf := [⟨⟨52970792889712541,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8725578153955205,[7, 0, 2, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10361222994260189,[2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t9098 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c8255,c8259,c8764,c8788,c8791,c8912,c9066,c9098]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8255,t8255,c8255.box),(f8259,t8259,c8259.box),(f8764,t8764,c8764.box),(f8788,t8788,c8788.box),(f8791,t8791,c8791.box),(f8912,t8912,c8912.box),(f9066,t9066,c9066.box),(f9098,t9098,c9098.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8255 : FifthStrict.CornerKernel.rawCheck f8255 t8255 c8255.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8255 : StrictCut c8255 := physical c8255 f8255 t8255 check8255
theorem check8259 : FifthStrict.CornerKernel.rawCheck f8259 t8259 c8259.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8259 : StrictCut c8259 := physical c8259 f8259 t8259 check8259
theorem check8764 : FifthStrict.CornerKernel.rawCheck f8764 t8764 c8764.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8764 : StrictCut c8764 := physical c8764 f8764 t8764 check8764
theorem check8788 : FifthStrict.CornerKernel.rawCheck f8788 t8788 c8788.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8788 : StrictCut c8788 := physical c8788 f8788 t8788 check8788
theorem check8791 : FifthStrict.CornerKernel.rawCheck f8791 t8791 c8791.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8791 : StrictCut c8791 := physical c8791 f8791 t8791 check8791
theorem check8912 : FifthStrict.CornerKernel.rawCheck f8912 t8912 c8912.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8912 : StrictCut c8912 := physical c8912 f8912 t8912 check8912
theorem check9066 : FifthStrict.CornerKernel.rawCheck f9066 t9066 c9066.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9066 : StrictCut c9066 := physical c9066 f9066 t9066 check9066
theorem check9098 : FifthStrict.CornerKernel.rawCheck f9098 t9098 c9098.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9098 : StrictCut c9098 := physical c9098 f9098 t9098 check9098
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8255
  · exact area8259
  · exact area8764
  · exact area8788
  · exact area8791
  · exact area8912
  · exact area9066
  · exact area9098
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0264
