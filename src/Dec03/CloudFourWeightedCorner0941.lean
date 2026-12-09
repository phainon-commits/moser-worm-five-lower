import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0941
def c21776 : Cut := ⟨21776,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f21776 : AnnotatedLeaf := [⟨⟨14388660856108724,[2, 7, 1, 4, 11, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17707391094952883,[0, 6, 2, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10010673679611820,[0, 6, 2, 7, 12, 1, 9, 4, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29950868407254507,[0, 2, 12, 1, 8, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t21776 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,1) (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done .done) .done)) .done) .done))
def c26042 : Cut := ⟨26042,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26042 : AnnotatedLeaf := [⟨⟨10321183183286658,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8250095814984507,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5937628620896034,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47548686418760735,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t26042 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (1,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done) .done))
def c26128 : Cut := ⟨26128,[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f26128 : AnnotatedLeaf := [⟨⟨22040390193431130,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28870614823426835,[0, 9, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18604991215733117,[2, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2541597805336852,[0, 8, 5, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t26128 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)) .done) .done)
def c26175 : Cut := ⟨26175,[(56593902016227524,61310060517579817),(0,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f26175 : AnnotatedLeaf := [⟨⟨22241660434251164,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4585095469190699,[4, 9, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17670351456297364,[4, 9, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27560486678188707,[4, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t26175 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (0,0) .done (.branch (2,1) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)) .done) .done)
def c26298 : Cut := ⟨26298,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f26298 : AnnotatedLeaf := [⟨⟨30251979985138352,[2, 10, 1, 3, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1389566353589964,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨18276535966141433,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22139511733058185,[5, 10, 1, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t26298 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done))) .done) .done)
def c26448 : Cut := ⟨26448,[(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f26448 : AnnotatedLeaf := [⟨⟨25301880664458606,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18834476043279664,[2, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26789311607045618,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1131925723144045,[0, 8, 3, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t26448 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) (.branch (0,0) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done)))
def c26554 : Cut := ⟨26554,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26554 : AnnotatedLeaf := [⟨⟨32445157807984766,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7956161359394819,[9, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨30782308487714686,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨873966382833663,[2, 7, 1, 5, 12, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t26554 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) .done .done))))))
def c26753 : Cut := ⟨26753,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f26753 : AnnotatedLeaf := [⟨⟨16964399532570488,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5546981339248706,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16828858189378829,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32717354976729911,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26753 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (0,0) .done .done))))))
def cuts : List Cut := [c21776,c26042,c26128,c26175,c26298,c26448,c26554,c26753]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21776,t21776,c21776.box),(f26042,t26042,c26042.box),(f26128,t26128,c26128.box),(f26175,t26175,c26175.box),(f26298,t26298,c26298.box),(f26448,t26448,c26448.box),(f26554,t26554,c26554.box),(f26753,t26753,c26753.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21776 : FifthStrict.CornerKernel.rawCheck f21776 t21776 c21776.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21776 : StrictCut c21776 := physical c21776 f21776 t21776 check21776
theorem check26042 : FifthStrict.CornerKernel.rawCheck f26042 t26042 c26042.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26042 : StrictCut c26042 := physical c26042 f26042 t26042 check26042
theorem check26128 : FifthStrict.CornerKernel.rawCheck f26128 t26128 c26128.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26128 : StrictCut c26128 := physical c26128 f26128 t26128 check26128
theorem check26175 : FifthStrict.CornerKernel.rawCheck f26175 t26175 c26175.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26175 : StrictCut c26175 := physical c26175 f26175 t26175 check26175
theorem check26298 : FifthStrict.CornerKernel.rawCheck f26298 t26298 c26298.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26298 : StrictCut c26298 := physical c26298 f26298 t26298 check26298
theorem check26448 : FifthStrict.CornerKernel.rawCheck f26448 t26448 c26448.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26448 : StrictCut c26448 := physical c26448 f26448 t26448 check26448
theorem check26554 : FifthStrict.CornerKernel.rawCheck f26554 t26554 c26554.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26554 : StrictCut c26554 := physical c26554 f26554 t26554 check26554
theorem check26753 : FifthStrict.CornerKernel.rawCheck f26753 t26753 c26753.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26753 : StrictCut c26753 := physical c26753 f26753 t26753 check26753
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21776
  · exact area26042
  · exact area26128
  · exact area26175
  · exact area26298
  · exact area26448
  · exact area26554
  · exact area26753
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0941
