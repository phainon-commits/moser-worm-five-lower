import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0956
def c26842 : Cut := ⟨26842,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f26842 : AnnotatedLeaf := [⟨⟨17502249736318163,[2, 10, 1, 5, 12, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨23787542839797080,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19556483335706913,[0, 9, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨843517436792654,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10367800689313124,[0, 9, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26842 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) (.branch (0,0) .done .done)))))
def c26847 : Cut := ⟨26847,[(61310060517579817,63668139768255964),(311266461089251372,321877817717294032),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26847 : AnnotatedLeaf := [⟨⟨8595835276630200,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12620871310726825,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24740260605992858,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5974442335349224,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20126184509228826,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩]
def t26847 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)) .done)
def c26928 : Cut := ⟨26928,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(0,4079545190056917),(-8610882487532389,-6458161865649292),(3399620991714097,4079545190056917),(-2152720621883098,0)]⟩
def f26928 : AnnotatedLeaf := [⟨⟨2067059707012312,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32657737261611502,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21241512990565334,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10005326779950750,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6085957298788035,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩]
def t26928 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))))
def c27370 : Cut := ⟨27370,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(0,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27370 : AnnotatedLeaf := [⟨⟨16498254328554860,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨27799298271225246,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3736360986795744,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8003602982485716,[2, 7, 10, 11, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨16020077468866367,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t27370 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)))))
def c27642 : Cut := ⟨27642,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f27642 : AnnotatedLeaf := [⟨⟨21617397106408543,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨9097021279494684,[0, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12360329209199375,[0, 9, 8, 5, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨26203538707749485,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2779307735075846,[0, 9, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩]
def t27642 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))) .done)
def c27858 : Cut := ⟨27858,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,7819128280942424),(-9418152720738551,-9149062643003164),(2719696793371278,3399620991714097),(-1883630544147711,-1749085505280018)]⟩
def f27858 : AnnotatedLeaf := [⟨⟨1076589957417157,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨19870233321262488,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4093857733665234,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4643343941263855,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨42373569084319200,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27858 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done))) .done)
def c28174 : Cut := ⟨28174,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,10611356628042660),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28174 : AnnotatedLeaf := [⟨⟨2200416554383534,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7556101488006261,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33677623763940141,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23590957713234366,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5032494518363631,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t28174 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,3) (.branch (0,0) .done .done) (.branch (2,1) .done (.branch (0,1) .done .done))) .done) .done)
def c28276 : Cut := ⟨28276,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12378143575827809,-11839963420357035),(2379734694199868,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f28276 : AnnotatedLeaf := [⟨⟨11459596085725971,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46250772042840786,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨215641789487676,[0, 9, 7, 8, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10707692170341884,[0, 9, 2, 8, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3423891949531617,[0, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t28276 : CornerProof.Search := (.branch (0,0) (.branch (0,3) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))) .done) .done)
def cuts : List Cut := [c26842,c26847,c26928,c27370,c27642,c27858,c28174,c28276]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26842,t26842,c26842.box),(f26847,t26847,c26847.box),(f26928,t26928,c26928.box),(f27370,t27370,c27370.box),(f27642,t27642,c27642.box),(f27858,t27858,c27858.box),(f28174,t28174,c28174.box),(f28276,t28276,c28276.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26842 : FifthStrict.CornerKernel.rawCheck f26842 t26842 c26842.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26842 : StrictCut c26842 := physical c26842 f26842 t26842 check26842
theorem check26847 : FifthStrict.CornerKernel.rawCheck f26847 t26847 c26847.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26847 : StrictCut c26847 := physical c26847 f26847 t26847 check26847
theorem check26928 : FifthStrict.CornerKernel.rawCheck f26928 t26928 c26928.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26928 : StrictCut c26928 := physical c26928 f26928 t26928 check26928
theorem check27370 : FifthStrict.CornerKernel.rawCheck f27370 t27370 c27370.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27370 : StrictCut c27370 := physical c27370 f27370 t27370 check27370
theorem check27642 : FifthStrict.CornerKernel.rawCheck f27642 t27642 c27642.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27642 : StrictCut c27642 := physical c27642 f27642 t27642 check27642
theorem check27858 : FifthStrict.CornerKernel.rawCheck f27858 t27858 c27858.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27858 : StrictCut c27858 := physical c27858 f27858 t27858 check27858
theorem check28174 : FifthStrict.CornerKernel.rawCheck f28174 t28174 c28174.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28174 : StrictCut c28174 := physical c28174 f28174 t28174 check28174
theorem check28276 : FifthStrict.CornerKernel.rawCheck f28276 t28276 c28276.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28276 : StrictCut c28276 := physical c28276 f28276 t28276 check28276
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26842
  · exact area26847
  · exact area26928
  · exact area27370
  · exact area27642
  · exact area27858
  · exact area28174
  · exact area28276
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0956
