import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0878
def c29038 : Cut := ⟨29038,[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(12918559768513571,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f29038 : AnnotatedLeaf := [⟨⟨8866104576892017,[0, 2, 11, 7, 12]⟩,.terminal⟩,⟨⟨7029852549342591,[0, 2, 10, 1, 3, 7]⟩,.terminal⟩,⟨⟨3931440353143166,[5, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨40058973713876853,[0, 9, 8, 5, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12171222844673306,[0, 2, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t29038 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done)
def c29096 : Cut := ⟨29096,[(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,5439393586742556),(-2152720621883098,0)]⟩
def f29096 : AnnotatedLeaf := [⟨⟨31462563314126072,[0, 8, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2999764698443390,[0, 9, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14997565294568716,[0, 9, 2, 10, 1, 3, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨5017144583459250,[0, 9, 5, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17580556147330504,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29096 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)) .done)
def c29445 : Cut := ⟨29445,[(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29445 : AnnotatedLeaf := [⟨⟨14043237934878122,[2, 12, 1, 9, 6, 4]⟩,.terminal⟩,⟨⟨22121795747167410,[0, 8, 5, 12, 1, 9, 6, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8362010626124549,[2, 3, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨22581790170975295,[2, 5, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨4948759558782558,[2, 12, 1, 6, 4, 11]⟩,(.rotate 1 .terminal)⟩]
def t29445 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,3) (.branch (1,3) .done (.branch (2,0) .done .done)) .done) .done))
def c29468 : Cut := ⟨29468,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29468 : AnnotatedLeaf := [⟨⟨17044683581831756,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32204289054509175,[2, 10, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14166020025850247,[9, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8135553847885256,[9, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨507047527851499,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t29468 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))))
def c29509 : Cut := ⟨29509,[(60131020892241743,61310060517579817),(330720614907329582,339563412097365133),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29509 : AnnotatedLeaf := [⟨⟨2253409147990491,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33026874480809752,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21185157466844211,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7321779480068449,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8270373462215031,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29509 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,2) (.branch (1,3) .done .done) .done))))
def c29631 : Cut := ⟨29631,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(0,14148475504056880),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29631 : AnnotatedLeaf := [⟨⟨19097549691298404,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16741214842722089,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨27932881649146293,[9, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨2811692870606381,[9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨5474254984154767,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t29631 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done))
def c29663 : Cut := ⟨29663,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(5305678314021330,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f29663 : AnnotatedLeaf := [⟨⟨19131726949341014,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11996289200088180,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17433200474773725,[0, 9, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨182065472897435,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23314311940827580,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29663 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) .done)
def c29789 : Cut := ⟨29789,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10198862975142293),(-11839963420357035,-9687242798473938),(3399620991714097,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f29789 : AnnotatedLeaf := [⟨⟨15155617429979772,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24102092228069052,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6909660835865637,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18841443417320936,[0, 9, 6, 7, 10, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7048780126692536,[0, 9, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29789 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done .done) (.branch (1,3) .done .done))) .done)
def cuts : List Cut := [c29038,c29096,c29445,c29468,c29509,c29631,c29663,c29789]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29038,t29038,c29038.box),(f29096,t29096,c29096.box),(f29445,t29445,c29445.box),(f29468,t29468,c29468.box),(f29509,t29509,c29509.box),(f29631,t29631,c29631.box),(f29663,t29663,c29663.box),(f29789,t29789,c29789.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29038 : FifthStrict.CornerKernel.rawCheck f29038 t29038 c29038.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29038 : StrictCut c29038 := physical c29038 f29038 t29038 check29038
theorem check29096 : FifthStrict.CornerKernel.rawCheck f29096 t29096 c29096.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29096 : StrictCut c29096 := physical c29096 f29096 t29096 check29096
theorem check29445 : FifthStrict.CornerKernel.rawCheck f29445 t29445 c29445.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29445 : StrictCut c29445 := physical c29445 f29445 t29445 check29445
theorem check29468 : FifthStrict.CornerKernel.rawCheck f29468 t29468 c29468.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29468 : StrictCut c29468 := physical c29468 f29468 t29468 check29468
theorem check29509 : FifthStrict.CornerKernel.rawCheck f29509 t29509 c29509.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29509 : StrictCut c29509 := physical c29509 f29509 t29509 check29509
theorem check29631 : FifthStrict.CornerKernel.rawCheck f29631 t29631 c29631.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29631 : StrictCut c29631 := physical c29631 f29631 t29631 check29631
theorem check29663 : FifthStrict.CornerKernel.rawCheck f29663 t29663 c29663.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29663 : StrictCut c29663 := physical c29663 f29663 t29663 check29663
theorem check29789 : FifthStrict.CornerKernel.rawCheck f29789 t29789 c29789.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29789 : StrictCut c29789 := physical c29789 f29789 t29789 check29789
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29038
  · exact area29096
  · exact area29445
  · exact area29468
  · exact area29509
  · exact area29631
  · exact area29663
  · exact area29789
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0878
