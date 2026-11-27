import BandPaths
namespace StanleyGraph
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
private theorem tc_0 : (List.range' 0 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_64 : (List.range' 64 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_128 : (List.range' 128 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_192 : (List.range' 192 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_256 : (List.range' 256 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_320 : (List.range' 320 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_384 : (List.range' 384 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_448 : (List.range' 448 64).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
private theorem tc_512 : (List.range' 512 16).all (fun i => checkTree (dm i) (treeAt i))=true := by rfl
theorem checkedTrees : ∀ i<528, (fun i => checkTree (dm i) (treeAt i)) i=true := by
  intro i hi
  by_cases h0 : i<64
  · exact chunk_sound tc_0 (by omega) (by omega)
  by_cases h64 : i<128
  · exact chunk_sound tc_64 (by omega) (by omega)
  by_cases h128 : i<192
  · exact chunk_sound tc_128 (by omega) (by omega)
  by_cases h192 : i<256
  · exact chunk_sound tc_192 (by omega) (by omega)
  by_cases h256 : i<320
  · exact chunk_sound tc_256 (by omega) (by omega)
  by_cases h320 : i<384
  · exact chunk_sound tc_320 (by omega) (by omega)
  by_cases h384 : i<448
  · exact chunk_sound tc_384 (by omega) (by omega)
  by_cases h448 : i<512
  · exact chunk_sound tc_448 (by omega) (by omega)
  exact chunk_sound tc_512 (by omega) (by omega)

end StanleyGraph
