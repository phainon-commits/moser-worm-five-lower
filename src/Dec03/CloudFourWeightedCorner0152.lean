import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0152
def c11603 : Cut := ⟨11603,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f11603 : AnnotatedLeaf := [⟨⟨11333151892459160,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5327061423456823,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨11962878483596275,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21268417876295633,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22166084362120042,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t11603 : CornerProof.Search := (.branch (2,3) .done .done)
def c11715 : Cut := ⟨11715,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11715 : AnnotatedLeaf := [⟨⟨2792494130669599,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17625878013660313,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16944772629221626,[0, 6, 2, 7, 10, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4632308181265102,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨30062141083111293,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11715 : CornerProof.Search := (.branch (2,1) .done .done)
def c11717 : Cut := ⟨11717,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11717 : AnnotatedLeaf := [⟨⟨2792494130669599,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17625878013660313,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16944772629221626,[0, 6, 2, 7, 10, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4632308181265102,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨30062141083111293,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11717 : CornerProof.Search := (.branch (2,1) .done .done)
def c11874 : Cut := ⟨11874,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f11874 : AnnotatedLeaf := [⟨⟨12058038150607410,[4, 6, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5839455325389044,[4, 6, 9, 10, 1]⟩,.terminal⟩,⟨⟨13407709599735822,[5, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22576232900049879,[9, 0, 7, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18176158062145779,[4, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11874 : CornerProof.Search := (.branch (1,0) .done .done)
def c11876 : Cut := ⟨11876,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13245580098615788),(12916323731298582,14465895629774429),(-18673891227395312,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(1583686845797162,4305441243766194)]⟩
def f11876 : AnnotatedLeaf := [⟨⟨12058038150607410,[4, 6, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5839455325389044,[4, 6, 9, 10, 1]⟩,.terminal⟩,⟨⟨13407709599735822,[5, 6, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨22576232900049879,[9, 0, 7, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18176158062145779,[4, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11876 : CornerProof.Search := (.branch (2,3) .done .done)
def c11886 : Cut := ⟨11886,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11886 : AnnotatedLeaf := [⟨⟨19012480945650355,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11140939989553032,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3556705703596756,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1489088124623784,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36858379274504006,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11886 : CornerProof.Search := (.branch (2,0) .done .done)
def c11890 : Cut := ⟨11890,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11890 : AnnotatedLeaf := [⟨⟨19012480945650355,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11140939989553032,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3556705703596756,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1489088124623784,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36858379274504006,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11890 : CornerProof.Search := (.branch (2,0) .done .done)
def c11892 : Cut := ⟨11892,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f11892 : AnnotatedLeaf := [⟨⟨19012480945650355,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11140939989553032,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3556705703596756,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1489088124623784,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36858379274504006,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11892 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c11603,c11715,c11717,c11874,c11876,c11886,c11890,c11892]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11603,t11603,c11603.box),(f11715,t11715,c11715.box),(f11717,t11717,c11717.box),(f11874,t11874,c11874.box),(f11876,t11876,c11876.box),(f11886,t11886,c11886.box),(f11890,t11890,c11890.box),(f11892,t11892,c11892.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11603 : FifthStrict.CornerKernel.rawCheck f11603 t11603 c11603.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11603 : StrictCut c11603 := physical c11603 f11603 t11603 check11603
theorem check11715 : FifthStrict.CornerKernel.rawCheck f11715 t11715 c11715.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11715 : StrictCut c11715 := physical c11715 f11715 t11715 check11715
theorem check11717 : FifthStrict.CornerKernel.rawCheck f11717 t11717 c11717.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11717 : StrictCut c11717 := physical c11717 f11717 t11717 check11717
theorem check11874 : FifthStrict.CornerKernel.rawCheck f11874 t11874 c11874.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11874 : StrictCut c11874 := physical c11874 f11874 t11874 check11874
theorem check11876 : FifthStrict.CornerKernel.rawCheck f11876 t11876 c11876.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11876 : StrictCut c11876 := physical c11876 f11876 t11876 check11876
theorem check11886 : FifthStrict.CornerKernel.rawCheck f11886 t11886 c11886.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11886 : StrictCut c11886 := physical c11886 f11886 t11886 check11886
theorem check11890 : FifthStrict.CornerKernel.rawCheck f11890 t11890 c11890.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11890 : StrictCut c11890 := physical c11890 f11890 t11890 check11890
theorem check11892 : FifthStrict.CornerKernel.rawCheck f11892 t11892 c11892.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11892 : StrictCut c11892 := physical c11892 f11892 t11892 check11892
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11603
  · exact area11715
  · exact area11717
  · exact area11874
  · exact area11876
  · exact area11886
  · exact area11890
  · exact area11892
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0152
