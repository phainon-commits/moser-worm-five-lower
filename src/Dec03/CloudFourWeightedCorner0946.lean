import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0946
def c33473 : Cut := ⟨33473,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7745947083833464),(-16998104958570491,-16318180760227671),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f33473 : AnnotatedLeaf := [⟨⟨21251402463001475,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨29596909153540756,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9941750076500710,[0, 9, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11267532344884993,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33473 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done)))
def c33600 : Cut := ⟨33600,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f33600 : AnnotatedLeaf := [⟨⟨17434916220710445,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1817685161648770,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29526322369586008,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23278670285982711,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t33600 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (2,0) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)) .done))
def c33770 : Cut := ⟨33770,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,14148475504056880),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4627855742529498),(0,5439393586742556),(-4305441243766195,0)]⟩
def f33770 : AnnotatedLeaf := [⟨⟨1869001267290941,[0, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4949085110043661,[0, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5711073414407666,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨59528434246185665,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33770 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done .done))))) .done)
def c2575 : Cut := ⟨2575,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f2575 : AnnotatedLeaf := [⟨⟨6827733664197183,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20665378010644556,[2, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17731401964615623,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8651515836867969,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18181564561602602,[2, 7, 10, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2575 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))) .done) .done)
def c2606 : Cut := ⟨2606,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(12916323731298582,15069044353181679),(-10878787173485114,0),(0,8610882487532388)]⟩
def f2606 : AnnotatedLeaf := [⟨⟨8999086731572912,[5, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨30356444287472184,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13546310030921193,[5, 9, 7, 1, 8]⟩,.terminal⟩,⟨⟨14076679576074190,[7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨5079073411887455,[5, 9, 7, 1]⟩,.terminal⟩]
def t2606 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))
def c2742 : Cut := ⟨2742,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-10878787173485114),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324)]⟩
def f2742 : AnnotatedLeaf := [⟨⟨12128151486572893,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5191221463077188,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10875754330533896,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40298712963879622,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3563753793864334,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2742 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done (.branch (2,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)) .done)
def c2847 : Cut := ⟨2847,[(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f2847 : AnnotatedLeaf := [⟨⟨9723901090634416,[4, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23792133268825266,[2, 1, 4, 12, 0, 5]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11258277051333979,[8, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17496787050114148,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9786495577020125,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩]
def t2847 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done))
def c2874 : Cut := ⟨2874,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f2874 : AnnotatedLeaf := [⟨⟨15490929805394989,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17302094043020224,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨7976093915125335,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6001218715119717,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25287257559267668,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2874 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done) .done))
def cuts : List Cut := [c33473,c33600,c33770,c2575,c2606,c2742,c2847,c2874]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33473,t33473,c33473.box),(f33600,t33600,c33600.box),(f33770,t33770,c33770.box),(f2575,t2575,c2575.box),(f2606,t2606,c2606.box),(f2742,t2742,c2742.box),(f2847,t2847,c2847.box),(f2874,t2874,c2874.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33473 : FifthStrict.CornerKernel.rawCheck f33473 t33473 c33473.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33473 : StrictCut c33473 := physical c33473 f33473 t33473 check33473
theorem check33600 : FifthStrict.CornerKernel.rawCheck f33600 t33600 c33600.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33600 : StrictCut c33600 := physical c33600 f33600 t33600 check33600
theorem check33770 : FifthStrict.CornerKernel.rawCheck f33770 t33770 c33770.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33770 : StrictCut c33770 := physical c33770 f33770 t33770 check33770
theorem check2575 : FifthStrict.CornerKernel.rawCheck f2575 t2575 c2575.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2575 : StrictCut c2575 := physical c2575 f2575 t2575 check2575
theorem check2606 : FifthStrict.CornerKernel.rawCheck f2606 t2606 c2606.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2606 : StrictCut c2606 := physical c2606 f2606 t2606 check2606
theorem check2742 : FifthStrict.CornerKernel.rawCheck f2742 t2742 c2742.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2742 : StrictCut c2742 := physical c2742 f2742 t2742 check2742
theorem check2847 : FifthStrict.CornerKernel.rawCheck f2847 t2847 c2847.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2847 : StrictCut c2847 := physical c2847 f2847 t2847 check2847
theorem check2874 : FifthStrict.CornerKernel.rawCheck f2874 t2874 c2874.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2874 : StrictCut c2874 := physical c2874 f2874 t2874 check2874
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33473
  · exact area33600
  · exact area33770
  · exact area2575
  · exact area2606
  · exact area2742
  · exact area2847
  · exact area2874
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0946
