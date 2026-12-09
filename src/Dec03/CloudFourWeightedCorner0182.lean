import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0182
def c32082 : Cut := ⟨32082,[(11790396253380733,14148475504056880),(378471719733521554,389083076361564214),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,11443092530250279),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f32082 : AnnotatedLeaf := [⟨⟨10963737034981668,[0, 9, 2, 3, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨15293593413550401,[0, 9, 6, 10, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8734537146688493,[0, 9, 2, 3, 4, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨16859749080629856,[0, 6, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20205977362077515,[0, 9, 6, 3, 8, 12]⟩,(.rotate 3 .terminal)⟩]
def t32082 : CornerProof.Search := (.branch (0,0) .done .done)
def c32149 : Cut := ⟨32149,[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-7795702852516654,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f32149 : AnnotatedLeaf := [⟨⟨5929017017823949,[4, 9, 2, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8306160009908999,[4, 5, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25267880241922096,[4, 0, 5, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24880008696404460,[4, 9, 5, 6, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨7674528071868428,[4, 0, 2, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32149 : CornerProof.Search := (.branch (1,0) .done .done)
def c32180 : Cut := ⟨32180,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32180 : AnnotatedLeaf := [⟨⟨8455238660871216,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨854667484778895,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31484105683902215,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3898718279114603,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27364863929261006,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32180 : CornerProof.Search := (.branch (0,0) .done .done)
def c32224 : Cut := ⟨32224,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f32224 : AnnotatedLeaf := [⟨⟨7090765636738254,[0, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6107903153520323,[8, 10, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20269636386881927,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6412690202749342,[0, 9, 2, 1, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32176598658038088,[0, 9, 8, 5, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32224 : CornerProof.Search := (.branch (1,0) .done .done)
def c32268 : Cut := ⟨32268,[(62489100142917890,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-9713132371435825,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f32268 : AnnotatedLeaf := [⟨⟨6598456848319632,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨35059899368545319,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3801467116415600,[0, 9, 5, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨21100638376608552,[0, 9, 8, 5, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5497132328038831,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t32268 : CornerProof.Search := (.branch (2,3) .done .done)
def c32296 : Cut := ⟨32296,[(66026219018932111,70742377520284405),(88427971900355503,99039328528398163),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f32296 : AnnotatedLeaf := [⟨⟨19674085940862830,[0, 8, 5, 3, 4]⟩,.terminal⟩,⟨⟨6557276005384550,[0, 8, 5, 3, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5451878861946320,[0, 9, 5, 1, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨25115542032119534,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15258811197614700,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 6 .terminal)⟩]
def t32296 : CornerProof.Search := (.branch (0,0) .done .done)
def c32420 : Cut := ⟨32420,[(4716158501352293,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]⟩
def f32420 : AnnotatedLeaf := [⟨⟨1580037847655044,[0, 2, 8, 3, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨2034975412713603,[0, 2, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3113690420634408,[0, 2, 8, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28712187282267582,[0, 2, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36616703074657296,[0, 2, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32420 : CornerProof.Search := (.branch (1,1) .done .done)
def c32421 : Cut := ⟨32421,[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194)]⟩
def f32421 : AnnotatedLeaf := [⟨⟨4843429509864045,[0, 8, 3, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4762868471211295,[0, 8, 3, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨9409651005505984,[4, 0, 8, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1793032098818258,[4, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨51248612952528351,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32421 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c32082,c32149,c32180,c32224,c32268,c32296,c32420,c32421]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32082,t32082,c32082.box),(f32149,t32149,c32149.box),(f32180,t32180,c32180.box),(f32224,t32224,c32224.box),(f32268,t32268,c32268.box),(f32296,t32296,c32296.box),(f32420,t32420,c32420.box),(f32421,t32421,c32421.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32082 : FifthStrict.CornerKernel.rawCheck f32082 t32082 c32082.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32082 : StrictCut c32082 := physical c32082 f32082 t32082 check32082
theorem check32149 : FifthStrict.CornerKernel.rawCheck f32149 t32149 c32149.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32149 : StrictCut c32149 := physical c32149 f32149 t32149 check32149
theorem check32180 : FifthStrict.CornerKernel.rawCheck f32180 t32180 c32180.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32180 : StrictCut c32180 := physical c32180 f32180 t32180 check32180
theorem check32224 : FifthStrict.CornerKernel.rawCheck f32224 t32224 c32224.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32224 : StrictCut c32224 := physical c32224 f32224 t32224 check32224
theorem check32268 : FifthStrict.CornerKernel.rawCheck f32268 t32268 c32268.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32268 : StrictCut c32268 := physical c32268 f32268 t32268 check32268
theorem check32296 : FifthStrict.CornerKernel.rawCheck f32296 t32296 c32296.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32296 : StrictCut c32296 := physical c32296 f32296 t32296 check32296
theorem check32420 : FifthStrict.CornerKernel.rawCheck f32420 t32420 c32420.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32420 : StrictCut c32420 := physical c32420 f32420 t32420 check32420
theorem check32421 : FifthStrict.CornerKernel.rawCheck f32421 t32421 c32421.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32421 : StrictCut c32421 := physical c32421 f32421 t32421 check32421
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32082
  · exact area32149
  · exact area32180
  · exact area32224
  · exact area32268
  · exact area32296
  · exact area32420
  · exact area32421
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0182
