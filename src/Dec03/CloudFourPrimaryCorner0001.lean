import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0001
def c407 : Cut := ⟨407,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-9132445441242076),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f407 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t407 : CornerProof.Search := (.branch (2,0) .done .done)
def c425 : Cut := ⟨425,[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(-3337103192622844,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f425 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 4, 8, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t425 : CornerProof.Search := (.branch (2,1) .done .done)
def c433 : Cut := ⟨433,[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-11453840640976977,-8721602583651366),(-5439393586742557,-2719696793371279),(0,1307992329280230)]⟩
def f433 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 12, 1, 10, 4]⟩,.terminal⟩]
def t433 : CornerProof.Search := (.branch (2,3) .done .done)
def c470 : Cut := ⟨470,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16928770150795277),(-12916323731298583,-12378143575827809),(-18443203163538528,-16318180760227671),(-16115307648245467,-13473821086579044),(-2719696793371279,-506131819946465),(-3351397257552148,-2152720621883098)]⟩
def f470 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t470 : CornerProof.Search := (.branch (2,3) .done .done)
def c506 : Cut := ⟨506,[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(-2955927167073490,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f506 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t506 : CornerProof.Search := (.branch (2,1) .done .done)
def c522 : Cut := ⟨522,[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(2046109970352101,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]⟩
def f522 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 4, 7, 0, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t522 : CornerProof.Search := (.branch (0,3) .done .done)
def c574 : Cut := ⟨574,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,3879146355709992)]⟩
def f574 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t574 : CornerProof.Search := (.branch (1,0) .done .done)
def c590 : Cut := ⟨590,[(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,1887289268484986),(-21757574346970227,-16318180760227671),(1801622156661114,4305441243766194),(-10878787173485114,-5439393586742557),(0,2152720621883097)]⟩
def f590 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩]
def t590 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c407,c425,c433,c470,c506,c522,c574,c590]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f407,t407,c407.box),(f425,t425,c425.box),(f433,t433,c433.box),(f470,t470,c470.box),(f506,t506,c506.box),(f522,t522,c522.box),(f574,t574,c574.box),(f590,t590,c590.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check407 : FifthStrict.CornerKernel.rawCheck f407 t407 c407.box = true := check_of_batch batchCheckOK 0 rfl
theorem area407 : StrictCut c407 := physical c407 f407 t407 check407
theorem check425 : FifthStrict.CornerKernel.rawCheck f425 t425 c425.box = true := check_of_batch batchCheckOK 1 rfl
theorem area425 : StrictCut c425 := physical c425 f425 t425 check425
theorem check433 : FifthStrict.CornerKernel.rawCheck f433 t433 c433.box = true := check_of_batch batchCheckOK 2 rfl
theorem area433 : StrictCut c433 := physical c433 f433 t433 check433
theorem check470 : FifthStrict.CornerKernel.rawCheck f470 t470 c470.box = true := check_of_batch batchCheckOK 3 rfl
theorem area470 : StrictCut c470 := physical c470 f470 t470 check470
theorem check506 : FifthStrict.CornerKernel.rawCheck f506 t506 c506.box = true := check_of_batch batchCheckOK 4 rfl
theorem area506 : StrictCut c506 := physical c506 f506 t506 check506
theorem check522 : FifthStrict.CornerKernel.rawCheck f522 t522 c522.box = true := check_of_batch batchCheckOK 5 rfl
theorem area522 : StrictCut c522 := physical c522 f522 t522 check522
theorem check574 : FifthStrict.CornerKernel.rawCheck f574 t574 c574.box = true := check_of_batch batchCheckOK 6 rfl
theorem area574 : StrictCut c574 := physical c574 f574 t574 check574
theorem check590 : FifthStrict.CornerKernel.rawCheck f590 t590 c590.box = true := check_of_batch batchCheckOK 7 rfl
theorem area590 : StrictCut c590 := physical c590 f590 t590 check590
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area407
  · exact area425
  · exact area433
  · exact area470
  · exact area506
  · exact area522
  · exact area574
  · exact area590
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0001
