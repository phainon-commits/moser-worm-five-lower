import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0241
def c18967 : Cut := ⟨18967,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-17199045936240559,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f18967 : AnnotatedLeaf := [⟨⟨44938845847522422,[0, 5, 11, 7]⟩,.terminal⟩,⟨⟨27118748190405513,[5, 10, 1, 7, 0, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t18967 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c18971 : Cut := ⟨18971,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f18971 : AnnotatedLeaf := [⟨⟨44938845847522422,[0, 5, 11, 7]⟩,.terminal⟩,⟨⟨27118748190405513,[5, 10, 1, 7, 0, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t18971 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c18974 : Cut := ⟨18974,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f18974 : AnnotatedLeaf := [⟨⟨44938845847522422,[0, 5, 11, 7]⟩,.terminal⟩,⟨⟨27118748190405513,[5, 10, 1, 7, 0, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t18974 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c18978 : Cut := ⟨18978,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f18978 : AnnotatedLeaf := [⟨⟨18886075261391126,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53171518776536809,[0, 8, 2, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩]
def t18978 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c18992 : Cut := ⟨18992,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]⟩
def f18992 : AnnotatedLeaf := [⟨⟨39747117814367925,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32310476223560010,[0, 8, 2, 5, 10, 1, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t18992 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) .done .done))
def c19080 : Cut := ⟨19080,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-679924198342820,0),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-1359848396685640,0),(596044565211051,2152720621883097)]⟩
def f19080 : AnnotatedLeaf := [⟨⟨67891374478968887,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨4166219558959048,[4, 0, 9, 2, 8, 10, 1, 6]⟩,.terminal⟩]
def t19080 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c19130 : Cut := ⟨19130,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f19130 : AnnotatedLeaf := [⟨⟨14430024855059189,[4, 0, 2, 1, 11]⟩,.terminal⟩,⟨⟨57627569182868746,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19130 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def c19250 : Cut := ⟨19250,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19250 : AnnotatedLeaf := [⟨⟨31246696520019137,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨40810897517908798,[0, 9, 2, 10, 1, 3, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19250 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c18967,c18971,c18974,c18978,c18992,c19080,c19130,c19250]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18967,t18967,c18967.box),(f18971,t18971,c18971.box),(f18974,t18974,c18974.box),(f18978,t18978,c18978.box),(f18992,t18992,c18992.box),(f19080,t19080,c19080.box),(f19130,t19130,c19130.box),(f19250,t19250,c19250.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18967 : FifthStrict.CornerKernel.rawCheck f18967 t18967 c18967.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18967 : StrictCut c18967 := physical c18967 f18967 t18967 check18967
theorem check18971 : FifthStrict.CornerKernel.rawCheck f18971 t18971 c18971.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18971 : StrictCut c18971 := physical c18971 f18971 t18971 check18971
theorem check18974 : FifthStrict.CornerKernel.rawCheck f18974 t18974 c18974.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18974 : StrictCut c18974 := physical c18974 f18974 t18974 check18974
theorem check18978 : FifthStrict.CornerKernel.rawCheck f18978 t18978 c18978.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18978 : StrictCut c18978 := physical c18978 f18978 t18978 check18978
theorem check18992 : FifthStrict.CornerKernel.rawCheck f18992 t18992 c18992.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18992 : StrictCut c18992 := physical c18992 f18992 t18992 check18992
theorem check19080 : FifthStrict.CornerKernel.rawCheck f19080 t19080 c19080.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19080 : StrictCut c19080 := physical c19080 f19080 t19080 check19080
theorem check19130 : FifthStrict.CornerKernel.rawCheck f19130 t19130 c19130.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19130 : StrictCut c19130 := physical c19130 f19130 t19130 check19130
theorem check19250 : FifthStrict.CornerKernel.rawCheck f19250 t19250 c19250.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19250 : StrictCut c19250 := physical c19250 f19250 t19250 check19250
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18967
  · exact area18971
  · exact area18974
  · exact area18978
  · exact area18992
  · exact area19080
  · exact area19130
  · exact area19250
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0241
