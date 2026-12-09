import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0622
def c21733 : Cut := ⟨21733,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21733 : AnnotatedLeaf := [⟨⟨7362712149286952,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11851098468512616,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨631193178087649,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7143972892065059,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7251376609368631,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37817240740607027,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21733 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c25496 : Cut := ⟨25496,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3762589149724788,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14073110761309414,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25496 : AnnotatedLeaf := [⟨⟨31826763466673783,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11208390786347988,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1047527113205618,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11552248688348257,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3511010088550522,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12911653894801766,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t25496 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)
def c25785 : Cut := ⟨25785,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f25785 : AnnotatedLeaf := [⟨⟨5218281477948536,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1777292344157064,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2496851264373651,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨12048408109616252,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17214211699099150,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33302549142733280,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t25785 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c25805 : Cut := ⟨25805,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f25805 : AnnotatedLeaf := [⟨⟨3410365448928263,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨19861824816231072,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10126290521706856,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨19641713365807064,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10012784030370519,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9004615854884160,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t25805 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c25920 : Cut := ⟨25920,[(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f25920 : AnnotatedLeaf := [⟨⟨771673277348266,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨12509019694208669,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17944244244732973,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22133837341642886,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11656339125527776,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7042480354467362,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25920 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c25997 : Cut := ⟨25997,[(66026219018932111,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,0)]⟩
def f25997 : AnnotatedLeaf := [⟨⟨15675042089742002,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8614922756830094,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16591501627539399,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19381374735283463,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1296895531855982,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10497857296676992,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t25997 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)
def c26014 : Cut := ⟨26014,[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(0,10611356628042660),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f26014 : AnnotatedLeaf := [⟨⟨19662967722670186,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18743469517051707,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15327285928634588,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6058703885685088,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6917792607402279,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5347374376484085,[0, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t26014 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))
def c26654 : Cut := ⟨26654,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f26654 : AnnotatedLeaf := [⟨⟨6009770156093387,[2, 1, 11, 5, 12, 9, 6]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨20559723563386444,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3072280149433600,[2, 1, 11, 4, 12, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22931816973076955,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17429012271235458,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2054990924702088,[2, 7, 1, 4, 12, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t26654 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) .done .done)))
def cuts : List Cut := [c21733,c25496,c25785,c25805,c25920,c25997,c26014,c26654]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21733,t21733,c21733.box),(f25496,t25496,c25496.box),(f25785,t25785,c25785.box),(f25805,t25805,c25805.box),(f25920,t25920,c25920.box),(f25997,t25997,c25997.box),(f26014,t26014,c26014.box),(f26654,t26654,c26654.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21733 : FifthStrict.CornerKernel.rawCheck f21733 t21733 c21733.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21733 : StrictCut c21733 := physical c21733 f21733 t21733 check21733
theorem check25496 : FifthStrict.CornerKernel.rawCheck f25496 t25496 c25496.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25496 : StrictCut c25496 := physical c25496 f25496 t25496 check25496
theorem check25785 : FifthStrict.CornerKernel.rawCheck f25785 t25785 c25785.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25785 : StrictCut c25785 := physical c25785 f25785 t25785 check25785
theorem check25805 : FifthStrict.CornerKernel.rawCheck f25805 t25805 c25805.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25805 : StrictCut c25805 := physical c25805 f25805 t25805 check25805
theorem check25920 : FifthStrict.CornerKernel.rawCheck f25920 t25920 c25920.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25920 : StrictCut c25920 := physical c25920 f25920 t25920 check25920
theorem check25997 : FifthStrict.CornerKernel.rawCheck f25997 t25997 c25997.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25997 : StrictCut c25997 := physical c25997 f25997 t25997 check25997
theorem check26014 : FifthStrict.CornerKernel.rawCheck f26014 t26014 c26014.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26014 : StrictCut c26014 := physical c26014 f26014 t26014 check26014
theorem check26654 : FifthStrict.CornerKernel.rawCheck f26654 t26654 c26654.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26654 : StrictCut c26654 := physical c26654 f26654 t26654 check26654
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21733
  · exact area25496
  · exact area25785
  · exact area25805
  · exact area25920
  · exact area25997
  · exact area26014
  · exact area26654
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0622
