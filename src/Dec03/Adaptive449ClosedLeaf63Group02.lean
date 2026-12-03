import Dec03.Adaptive449Kernel
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Adaptive449ClosedLeaf63
def bn111101111111 : Box := [(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(224607048626902978,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,0),(-679924198342820,0),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-8610882487532389,0)]
def tn111101111111 : Plan := .reject (.corner [⟨⟨72057594037927936,[0, 8, 2, 3, 6]⟩,.terminal⟩] .done)
theorem okn111101111111 : Adaptive449Kernel.check tn111101111111 bn111101111111 = true := by decide +kernel
def bn11111 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0)]
def tn11111 : Plan := .reject (.corner [⟨⟨9424213841799936,[11, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨5035487412679424,[1, 6, 10, 0, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26563111270982912,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨29423178622542080,[7, 8, 12, 1, 5, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1611602889923584,[7, 8, 12, 1, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done)
theorem okn11111 : Adaptive449Kernel.check tn11111 bn11111 = true := by decide +kernel
#print axioms okn11111
end FifthStrict.Adaptive449ClosedLeaf63
