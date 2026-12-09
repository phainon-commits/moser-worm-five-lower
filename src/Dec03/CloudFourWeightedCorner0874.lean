import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0874
def c26684 : Cut := ⟨26684,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f26684 : AnnotatedLeaf := [⟨⟨9867632149544088,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39189513997152989,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10408396939396173,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7216313254462277,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5375737697372406,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26684 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,0) .done .done) .done))))
def c26754 : Cut := ⟨26754,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f26754 : AnnotatedLeaf := [⟨⟨37913248625251394,[2, 7, 1, 4, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨4450045347067642,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨331136494391980,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20954836341211104,[0, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8408327230005813,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t26754 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done))
def c26825 : Cut := ⟨26825,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26825 : AnnotatedLeaf := [⟨⟨994898983713989,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17189618984310927,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28806842930334683,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8390850580521458,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16675382559046876,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t26825 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (2,1) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)) .done)
def c26829 : Cut := ⟨26829,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26829 : AnnotatedLeaf := [⟨⟨1019460536212657,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31598899628157721,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30492473862564599,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3249818243697632,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5696941767295324,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26829 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done) .done)
def c26843 : Cut := ⟨26843,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7256142073544113,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f26843 : AnnotatedLeaf := [⟨⟨17502249736318163,[2, 10, 1, 5, 12, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨23787542839797080,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19556483335706913,[0, 9, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨843517436792654,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10367800689313124,[0, 9, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26843 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) .done .done)))))
def c26972 : Cut := ⟨26972,[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f26972 : AnnotatedLeaf := [⟨⟨11175889496787556,[0, 9, 6, 2, 10, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨12448390722815533,[0, 2, 10, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨24056795983867775,[0, 2, 10, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5803543843972629,[0, 9, 6, 7, 10, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨18572973990484441,[0, 9, 2, 10, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t26972 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done))
def c27089 : Cut := ⟨27089,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f27089 : AnnotatedLeaf := [⟨⟨26399397877643225,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13979429191932042,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13838459606066318,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11846117283003061,[6, 2, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨5994190079283289,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27089 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done)))))
def c27154 : Cut := ⟨27154,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27154 : AnnotatedLeaf := [⟨⟨2104023163083542,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨890636978397965,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2852476673386621,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20512836119291529,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨45697621103768276,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27154 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,3) .done .done) (.branch (0,3) .done .done))) .done)
def cuts : List Cut := [c26684,c26754,c26825,c26829,c26843,c26972,c27089,c27154]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26684,t26684,c26684.box),(f26754,t26754,c26754.box),(f26825,t26825,c26825.box),(f26829,t26829,c26829.box),(f26843,t26843,c26843.box),(f26972,t26972,c26972.box),(f27089,t27089,c27089.box),(f27154,t27154,c27154.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26684 : FifthStrict.CornerKernel.rawCheck f26684 t26684 c26684.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26684 : StrictCut c26684 := physical c26684 f26684 t26684 check26684
theorem check26754 : FifthStrict.CornerKernel.rawCheck f26754 t26754 c26754.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26754 : StrictCut c26754 := physical c26754 f26754 t26754 check26754
theorem check26825 : FifthStrict.CornerKernel.rawCheck f26825 t26825 c26825.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26825 : StrictCut c26825 := physical c26825 f26825 t26825 check26825
theorem check26829 : FifthStrict.CornerKernel.rawCheck f26829 t26829 c26829.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26829 : StrictCut c26829 := physical c26829 f26829 t26829 check26829
theorem check26843 : FifthStrict.CornerKernel.rawCheck f26843 t26843 c26843.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26843 : StrictCut c26843 := physical c26843 f26843 t26843 check26843
theorem check26972 : FifthStrict.CornerKernel.rawCheck f26972 t26972 c26972.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26972 : StrictCut c26972 := physical c26972 f26972 t26972 check26972
theorem check27089 : FifthStrict.CornerKernel.rawCheck f27089 t27089 c27089.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27089 : StrictCut c27089 := physical c27089 f27089 t27089 check27089
theorem check27154 : FifthStrict.CornerKernel.rawCheck f27154 t27154 c27154.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27154 : StrictCut c27154 := physical c27154 f27154 t27154 check27154
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26684
  · exact area26754
  · exact area26825
  · exact area26829
  · exact area26843
  · exact area26972
  · exact area27089
  · exact area27154
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0874
