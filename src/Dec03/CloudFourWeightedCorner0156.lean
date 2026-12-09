import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0156
def c15431 : Cut := ⟨15431,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-5439393586742557,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f15431 : AnnotatedLeaf := [⟨⟨13880640090122847,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2366124444464660,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16886339884350831,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26603501634670501,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12320987984319094,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t15431 : CornerProof.Search := (.branch (1,0) .done .done)
def c15519 : Cut := ⟨15519,[(56593902016227524,58951981266903670),(84890853024341283,86659412462348393),(0,7074237752028440),(10878787173485113,16318180760227669),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f15519 : AnnotatedLeaf := [⟨⟨920464858241531,[2, 5, 10, 1, 7, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10253319392704829,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨76712442478471,[2, 5, 1, 4, 12, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨30224410503262248,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨30582686841240855,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t15519 : CornerProof.Search := (.branch (0,3) .done .done)
def c15603 : Cut := ⟨15603,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f15603 : AnnotatedLeaf := [⟨⟨1447542596716188,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20423968857658839,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18403423192289137,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19925916207213500,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11856743184050270,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t15603 : CornerProof.Search := (.branch (1,0) .done .done)
def c15762 : Cut := ⟨15762,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15762 : AnnotatedLeaf := [⟨⟨26350615652762467,[0, 9, 2, 8, 10, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5553060688789437,[0, 9, 7, 8, 10, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4602630319809229,[0, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16837784090829712,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18713503285737090,[0, 7, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t15762 : CornerProof.Search := (.branch (0,3) .done .done)
def c15765 : Cut := ⟨15765,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15765 : AnnotatedLeaf := [⟨⟨28480825796849107,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14448077083805541,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19994002995474374,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7548805937284196,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1585882224514716,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t15765 : CornerProof.Search := (.branch (1,3) .done .done)
def c15772 : Cut := ⟨15772,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f15772 : AnnotatedLeaf := [⟨⟨2478064187308385,[2, 1, 11, 5, 0, 6]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨5573157119400954,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨15041860034328258,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19492451857288448,[2, 1, 5, 12, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨29472060839601888,[2, 7, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t15772 : CornerProof.Search := (.branch (0,0) .done .done)
def c15825 : Cut := ⟨15825,[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f15825 : AnnotatedLeaf := [⟨⟨4241066934807748,[9, 2, 1, 5]⟩,.terminal⟩,⟨⟨2458437358495180,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18990201078849317,[2, 1, 5, 0, 6]⟩,.terminal⟩,⟨⟨21274524592006742,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨25093364073768946,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩]
def t15825 : CornerProof.Search := (.branch (1,3) .done .done)
def c15853 : Cut := ⟨15853,[(56593902016227524,61310060517579817),(334257733783343802,336026293221350912),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15853 : AnnotatedLeaf := [⟨⟨35176639660473383,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18420834324621333,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4943743264424848,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3783227249694373,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9733149538713996,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15853 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c15431,c15519,c15603,c15762,c15765,c15772,c15825,c15853]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15431,t15431,c15431.box),(f15519,t15519,c15519.box),(f15603,t15603,c15603.box),(f15762,t15762,c15762.box),(f15765,t15765,c15765.box),(f15772,t15772,c15772.box),(f15825,t15825,c15825.box),(f15853,t15853,c15853.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15431 : FifthStrict.CornerKernel.rawCheck f15431 t15431 c15431.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15431 : StrictCut c15431 := physical c15431 f15431 t15431 check15431
theorem check15519 : FifthStrict.CornerKernel.rawCheck f15519 t15519 c15519.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15519 : StrictCut c15519 := physical c15519 f15519 t15519 check15519
theorem check15603 : FifthStrict.CornerKernel.rawCheck f15603 t15603 c15603.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15603 : StrictCut c15603 := physical c15603 f15603 t15603 check15603
theorem check15762 : FifthStrict.CornerKernel.rawCheck f15762 t15762 c15762.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15762 : StrictCut c15762 := physical c15762 f15762 t15762 check15762
theorem check15765 : FifthStrict.CornerKernel.rawCheck f15765 t15765 c15765.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15765 : StrictCut c15765 := physical c15765 f15765 t15765 check15765
theorem check15772 : FifthStrict.CornerKernel.rawCheck f15772 t15772 c15772.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15772 : StrictCut c15772 := physical c15772 f15772 t15772 check15772
theorem check15825 : FifthStrict.CornerKernel.rawCheck f15825 t15825 c15825.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15825 : StrictCut c15825 := physical c15825 f15825 t15825 check15825
theorem check15853 : FifthStrict.CornerKernel.rawCheck f15853 t15853 c15853.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15853 : StrictCut c15853 := physical c15853 f15853 t15853 check15853
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15431
  · exact area15519
  · exact area15603
  · exact area15762
  · exact area15765
  · exact area15772
  · exact area15825
  · exact area15853
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0156
