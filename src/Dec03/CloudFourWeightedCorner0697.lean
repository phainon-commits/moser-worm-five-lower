import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0697
def c6572 : Cut := ⟨6572,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,13291155085692898),(-5439393586742557,0),(2930984430897260,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6572 : AnnotatedLeaf := [⟨⟨9800369546176187,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20874862046591769,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29734093481934073,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11648268963225904,[9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6572 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))))
def c6620 : Cut := ⟨6620,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6620 : AnnotatedLeaf := [⟨⟨2753864630966618,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3059619269873166,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨233779766986575,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨66010330370101575,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6620 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))
def c6907 : Cut := ⟨6907,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6907 : AnnotatedLeaf := [⟨⟨16725268048074716,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16545010932557257,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14128064841112273,[5, 1, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨24659250216183688,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6907 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done))
def c6966 : Cut := ⟨6966,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8010898533655284,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6966 : AnnotatedLeaf := [⟨⟨12981603443926114,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21677796142019104,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24677223109519004,[2, 10, 1, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨12720971342463711,[0, 9, 6, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t6966 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c7134 : Cut := ⟨7134,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9160706429623751),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7134 : AnnotatedLeaf := [⟨⟨12807888640736252,[9, 2, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25890252294993465,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26879860161640135,[0, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6479592940558082,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7134 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def c7177 : Cut := ⟨7177,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f7177 : AnnotatedLeaf := [⟨⟨38598226779225996,[7, 0, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17003951657707531,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨13694228909667219,[7, 0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨2761186691327188,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7177 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def c7424 : Cut := ⟨7424,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f7424 : AnnotatedLeaf := [⟨⟨3896426054990662,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨26909739446348574,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨35022346409297264,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6229082127291433,[0, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t7424 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (1,0) .done .done))))
def c7660 : Cut := ⟨7660,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f7660 : AnnotatedLeaf := [⟨⟨9445118824710244,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12507167657419539,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2665905724698465,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47439401831099686,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7660 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done))))
def cuts : List Cut := [c6572,c6620,c6907,c6966,c7134,c7177,c7424,c7660]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6572,t6572,c6572.box),(f6620,t6620,c6620.box),(f6907,t6907,c6907.box),(f6966,t6966,c6966.box),(f7134,t7134,c7134.box),(f7177,t7177,c7177.box),(f7424,t7424,c7424.box),(f7660,t7660,c7660.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6572 : FifthStrict.CornerKernel.rawCheck f6572 t6572 c6572.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6572 : StrictCut c6572 := physical c6572 f6572 t6572 check6572
theorem check6620 : FifthStrict.CornerKernel.rawCheck f6620 t6620 c6620.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6620 : StrictCut c6620 := physical c6620 f6620 t6620 check6620
theorem check6907 : FifthStrict.CornerKernel.rawCheck f6907 t6907 c6907.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6907 : StrictCut c6907 := physical c6907 f6907 t6907 check6907
theorem check6966 : FifthStrict.CornerKernel.rawCheck f6966 t6966 c6966.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6966 : StrictCut c6966 := physical c6966 f6966 t6966 check6966
theorem check7134 : FifthStrict.CornerKernel.rawCheck f7134 t7134 c7134.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7134 : StrictCut c7134 := physical c7134 f7134 t7134 check7134
theorem check7177 : FifthStrict.CornerKernel.rawCheck f7177 t7177 c7177.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7177 : StrictCut c7177 := physical c7177 f7177 t7177 check7177
theorem check7424 : FifthStrict.CornerKernel.rawCheck f7424 t7424 c7424.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7424 : StrictCut c7424 := physical c7424 f7424 t7424 check7424
theorem check7660 : FifthStrict.CornerKernel.rawCheck f7660 t7660 c7660.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7660 : StrictCut c7660 := physical c7660 f7660 t7660 check7660
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6572
  · exact area6620
  · exact area6907
  · exact area6966
  · exact area7134
  · exact area7177
  · exact area7424
  · exact area7660
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0697
